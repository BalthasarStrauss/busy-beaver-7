(* SBC7_13966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13966_00 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0RG_1LE1RA_1RD0LF_0LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13966_01 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RA_1RE0LA_0RF0RG_1LD---_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13966_02 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RC_0LA1LG_1LF0RA_0LA0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LC_0RA1RG_1RF0LA_0RA0RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13966_03 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA---_0RF0LG_1LD1RA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13966_04 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA---_0RF0LG_1LD1RA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13966_05 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RE_0LA---_0RF0LG_1LD1RA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13966_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RG_1LA0RB_1LA1RF_0RA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13966_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD1RE_1LA---_0RF0LG_0LA0RB_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13966_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0LA_0LE0LA_1RD1RF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0RA_0RE0RA_1LD1LF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13966_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0LA_0LE0LA_1RF0RD_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0RA_0RE0RA_1LF0LD_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_13966_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0LA_0LE0LA_1RF1RF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0RA_0RE0RA_1LF1LF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13966_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0RB_1RE1RG_0LB0LA_1LG0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13966_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0RF_1LD1RA_1LB1RE_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0LF_1RD1LA_1RB1LE_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13966_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0RF_1LD1RA_1LB1RE_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0LF_1RD1LA_1RB1LE_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13966_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD---_1RA0RF_1RF1LA_1LG1RD_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
