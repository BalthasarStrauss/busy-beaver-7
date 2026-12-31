(* SBC7_16809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16809_00 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RG0LD_1LE---_1RF0LB_1LC1RG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LE_1LG0RD_1RE---_1LF0RB_1RC1LG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_16809_01 : ~halts (TM_from_str "1RB1RD_0LC0RF_0RA1RD_0RE0LB_1LF1RG_0LG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16809_02 : ~halts (TM_from_str "1RB1RD_0LC0RF_0RG0RD_0LE---_1RF0LF_0RG0LC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16809_03 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA0LD_0RE1RF_0RB0LG_1RG---_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16809_04 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA0LD_0RE1RG_0RB0LA_1RG---_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16809_05 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA0LD_0RE1RG_0RB0LA_1RG---_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16809_06 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA0LD_0RE1RG_0RB0LG_1RG---_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_16809_07 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA1LD_0LE0LC_1LB0RC_0RE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LF_1RA1RD_0RE0RC_1RB0LC_0LE0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_16809_08 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA1LD_0LE0LG_1LB0RC_0RE0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LF_1RA1RD_0RE0RG_1RB0LC_0LE0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16809_09 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA1RD_0RE1LE_0RB0LC_1RG---_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16809_10 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA1RD_0RE1LE_0RB0LC_1RG---_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16809_11 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA1RD_0RE1LE_0RB0LC_1RG---_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16809_12 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA1RD_0RE1LE_0RB0LC_1RG---_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16809_13 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LA1RD_0RE1LG_0RB0LG_1RG---_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16809_14 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LC_1RE0LC_1LD0RA_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
