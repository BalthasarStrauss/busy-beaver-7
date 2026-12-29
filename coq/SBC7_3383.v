(* SBC7_3383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3383_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA---_0LB1LD_1LE1RB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA---_0RB1RD_1RE1LB_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3383_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA---_0LB1LD_1LE1RB_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA---_0RB1RD_1RE1LB_1LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_3383_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA0LC_0LC0RA_1LC1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA0RC_0RC0LA_1RC1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_3383_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA0LC_0LC1RB_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA0RC_0RC1LB_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_3383_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LG_1LA0LC_0LC1RG_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RG_1RA0RC_0RC1LG_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_0LF0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_0LG0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_0LG0RE_1LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_0LG0RG_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_0LG0RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_0LG1RF_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_1LG0RC_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3383_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC1LD_1LG0RG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_3383_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LE_1LF1LD_1RC1RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_3383_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LE_1RE1LD_0RF0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.
