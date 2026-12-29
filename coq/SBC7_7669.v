(* SBC7_7669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7669_00 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0LE_0RA---_0LD0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0RE_0LA---_0RD0LG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7669_01 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0LE_0RA0LG_0LA0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0RE_0LA0RG_0RA0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7669_02 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0LE_0RA0LG_1LC1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0RE_0LA0RG_1RC1LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7669_03 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0LE_0RA0LG_1RD1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0RE_0LA0RG_1LD1LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7669_04 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0LE_0RA0LG_1RG1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0RE_0LA0RG_1LG1LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7669_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0LE_0RF---_1RB1RG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0RE_0LF---_1LB1LG_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_06 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0RE_0LF1RB_1LB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0LE_0RF1LB_1RB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_07 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA0RE_1LA0LG_---1RE_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA0LE_1RA0RG_---1LE_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_08 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA1RE_0LB0LF_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA1LE_0RB0RF_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_09 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA1RE_0LB0LG_0LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA1LE_0RB0RG_0RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_10 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA1RE_0LB0LG_0RC---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA1LE_0RB0RG_0LC---_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_11 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA1RE_0LB0LG_0RE---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA1LE_0RB0RG_0LE---_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_12 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA1RE_0LB0RB_0LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA1LE_0RB0LB_0RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_13 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA1RE_0LB0RD_0LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA1LE_0RB0LD_0RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7669_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RD_0LA1RE_0LB1RA_0LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LD_0RA1LE_0RB1LA_0RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
