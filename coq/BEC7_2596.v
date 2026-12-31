(* BEC7_2596.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2596) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB1LD_1RE1RG_1LC1LE_---0RG_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB1RD_1LE1LG_1RC1RE_---0LG_1LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2596_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD1LC_---1LE_0LF0RA_1LG1LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD1RC_---1RE_0RF0LA_1RG1RC_0LE1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1LE0LC_1LC1LC_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1RE0RC_1RC1RC_1LB0LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1LE0LC_1RF1LC_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1RE0RC_1LF1RC_1LB0LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0LE_0RA1RB_0LE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RE_0LA1LB_0RE1LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0LE_0RA1RB_0LG1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0RE_0LA1LB_0RG1LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LF_1LA1RG_0LC0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RF_1RA1LG_0RC0LE_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LC_1RB0RE_0LC0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RC_1LB0LE_0RC0LG_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LC_1RB0RE_0LC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RC_1LB0LE_0RC1LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB1RF_1RB0RE_0LC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB1LF_1LB0LE_0RC0LG_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2596_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB1RF_1RB0RE_0LC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB1LF_1LB0LE_0RC1LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2596_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1RD_1LA1RC_0LE0LD_0RG0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1LD_1RA1LC_0RE0RD_0LG0LC_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [1] [0] [0;0] [0;1] [0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2596_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1RD_1LA1RC_0LE0LD_0RG0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1LD_1RA1LC_0RE0RD_0LG0LC_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2596_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1RD_1LA1RC_0LE0LD_0RG0RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1LD_1RA1LC_0RE0RD_0LG0LC_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2596_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1RD_1LA1RC_0LE0LD_1RG0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE1LD_1RA1LC_0RE0RD_1LG0LC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE0LC_1LC1LC_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1RE0RC_1RC1RC_1LB0LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE0LC_1RA1LC_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1RE0RC_1LA1RC_1LB0LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2596_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE0LC_1RF1LC_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1RE0RC_1LF1RC_1LB0LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2596_20 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0RE1LB_1RC0RB_0RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0LE1RB_1LC0LB_0LC1LG_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A B [1] [1] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2596_21 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0RE1LB_1RF1RG_1RC1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0LE1RB_1LF1LG_1LC1LE_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A B [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2596_22 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_0RE1LB_1RA0RB_0LG0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_0LE1RB_1LA0LB_0RG0LG_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2596_23 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_0RE1LB_1RA0RB_1LF0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_0LE1RB_1LA0LB_1RF0RG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2596_24 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_0RE1LB_1RA0RB_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_0LE1RB_1LA0LB_1LC0LG_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.
