(* SBC7_14697.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14697) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14697_00 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LA1LD_0LE0RD_1RG1LF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RA1RD_0RE0LD_1LG1RF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14697_01 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LA1LD_0LE0RD_1RG1LF_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RA1RD_0RE0LD_1LG1RF_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14697_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LA1LD_0LE1LG_1RG1LF_0LB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RA1RD_0RE1RG_1LG1RF_0RB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14697_03 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0LG_1RE1LD_---1RF_1RA1LB_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_14697_04 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RA_0RF0LE_1LB0LF_1LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_14697_05 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RA_0RF0LE_1LB0LF_1LG---_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14697_06 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_1RE1LD_1RF1LB_0RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14697_07 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1LF_0LE1LD_1RE1RA_0RF0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14697_08 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0LA1LF_1LG0LC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14697_09 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0RC0RF_1LG1LF_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14697_10 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0RC1LF_1LG0LC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14697_11 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LC1LF_1LG0LC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14697_12 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LF0RD_0LG0LC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14697_13 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LF1LF_0LG0LC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14697_14 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LF1LF_1LG0LC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
