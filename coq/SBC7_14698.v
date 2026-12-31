(* SBC7_14698.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14698) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14698_00 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1RD1LF_1LG0LC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14698_01 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1RD1LF_1LG0LC_1RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14698_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RD1LE_1LF0LD_0LG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14698_03 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RE1LE_1LF0LD_0LG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14698_04 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RE1LE_1LF0LD_1LG---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14698_05 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0RE1LE_1LF0LD_1LG---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14698_06 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD1LA_0LE0RA_0LF1LG_1RB1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD1RA_0RE0LA_0RF1RG_1LB1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14698_07 : ~halts (TM_from_str "1RB0RC_1RC0LD_1RD1RG_0LE---_0LF1LE_1RF1RG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14698_08 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1LB_1LB1RE_0RF0LC_0LB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_14698_09 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1RB_1RE1RA_0RF1LG_1LA---_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_14698_10 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1RB_1RE1RA_1RF1LG_0LE---_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_14698_11 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD1RB_1RE1RA_1RF1LG_1LC---_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14698_12 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LA1LD_0LA0RD_---1LF_0LG0LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_1RA1RD_0RA0LD_---1RF_0RG0RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14698_13 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LA1LD_0LA0RD_0LA1LF_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_1RA1RD_0RA0LD_0RA1RF_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14698_14 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0LF_1LA0RA_0RB0LA_1RA0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
