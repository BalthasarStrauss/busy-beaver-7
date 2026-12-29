(* SBC7_3484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3484_00 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1LF_1LA1LD_0LB0LG_1LB0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1RF_1RA1RD_0RB0RG_1RB0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3484_01 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1LF_1LA1LD_0LB0LG_1LF0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1RF_1RA1RD_0RB0RG_1RF0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3484_02 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1LF_1LA1LD_1LD0LG_1LB0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1RF_1RA1RD_1RD0RG_1RB0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3484_03 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1LF_1LA1LD_1LD0LG_1LF0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1RF_1RA1RD_1RD0RG_1RF0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3484_04 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RA_0LA0LF_0RC1LD_---0RG_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3484_05 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RA_0LA0LF_0RC1LD_0RG0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3484_06 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RA_0LA0LG_0RF1LD_1LD0RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3484_07 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RE_0LA0RF_1RF1RG_0RD0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3484_08 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RF_0LA0RE_0RC0LB_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3484_09 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RF_0LA0RE_0RC0LE_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3484_10 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RF_0LA0RE_0RC1LD_0RD0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3484_11 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RF_0LA0RG_0RC0LB_1RE0RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3484_12 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RF_0LA0RG_0RC0LB_1RE0RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3484_13 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD---_1LA0RE_1RF1LG_0LB0RC_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3484_14 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LE_0RE0RA_1LF0RC_0LA0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.
