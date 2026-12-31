(* SBC7_14086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14086_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD0RC_1RE1RG_1LB1RF_0RA---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14086_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD1RF_0LG1LA_1RF1LD_1RA0RC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14086_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RC_1LA0RF_0LD0RE_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14086_03 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RE_0RE0RG_1LF0RC_0LA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14086_04 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RF_1LA---_0RD1LA_1RA0RG_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14086_05 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RG_1LA---_0LF1LA_1LB1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14086_06 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RG_1LA0RG_1LD1LF_---0RB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14086_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RG_1LA0RG_1LD1LF_---1RC_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14086_08 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RA_1RF0LA_1LD1RC_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14086_09 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RA_1RF0LA_1LD1RE_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14086_10 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RA_1RF0LA_1LD1RE_1RC1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14086_11 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD1RG_0LD0RA_1LF1RD_1LA0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD1LG_0RD0LA_1RF1LD_1RA0RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14086_12 : ~halts (TM_from_str "1RB0LE_1RC1LD_0LB1LF_---0LE_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14086_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE0RF_0LB1RG_0LG1RC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE0LF_0RB1LG_0RG1LC_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14086_14 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE1LF_0LB1RF_0RG0LA_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE1RF_0RB1LF_0LG0RA_0LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
