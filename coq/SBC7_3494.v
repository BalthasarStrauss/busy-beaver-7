(* SBC7_3494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RG_0LA0RB_0RF1LD_0LB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3494_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RG_0LA0RB_0RF1RD_0LB---_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RG_0LA0RB_0RF1RD_0LB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3494_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RG_0LA0RB_0RF1RD_1LD---_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD---_1LA0RC_1LF0RA_1LA0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD---_1RA0LC_1RF0LA_1RA0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0LF_1LA1LF_1RC0LG_---0RB_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0LF_1LA1LF_1RC0LG_---0RB_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0LF_1LA1LF_1RC1LG_---0RB_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RA_1LA0RC_1LF1LD_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LA_1RA0LC_1RF1RD_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RA_1LA0RC_1LF1LD_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LA_1RA0LC_1RF1RD_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_3494_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LC0RF_0LF0LB_0LG1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_3494_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LC1RA_0LF0LB_0LG1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_3494_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1RE0RF_0LF0LB_0LG1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3494_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RC_1LA0RC_1LF1LD_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0LC_1RA0LC_1RF1RD_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3494_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RG_0LE0LA_1LF1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LG_0RE0RA_1RF1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
