(* BEC7_3033.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3033) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3033_00 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD1LF_1LE1RD_0LF1RC_1RA0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD1RF_1RE1LD_0RF1LC_1LA0RE_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3033_02 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD1LF_1LE1RD_0LF1RC_1RA0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD1RF_1RE1LD_0RF1LC_1LA0RE_1RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3033_03 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD1LF_1LE1RD_0LF1RC_1RA0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD1RF_1RE1LD_0RF1LC_1LA0RE_1RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3033_04 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD1LF_1LE1RD_0LF1RC_1RA0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD1RF_1RE1LD_0RF1LC_1LA0RE_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3033_06 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RA_1RE0LD_1LB1RD_0RE0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LA_1LE0RD_1RB1LD_0LE0RD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3033_07 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RF_1LE0LA_0LG0LA_---1RA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LF_1RE0RA_0RG0RA_---1LA_0RD0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3033_08 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RF_1LE0RB_0LD0LA_---1RA_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LF_1RE0LB_0RD0RA_---1LA_0RE1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3033_09 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RF_1LE0RF_1RB0LE_0RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LF_1RE0LF_1LB0RE_0LE1LA_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3033_10 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RF_1LE0RG_1RB0LE_---1RA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LF_1RE0LG_1LB0RE_---1LA_0LE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3033_11 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RF_1LE1LA_0LD0LA_---1RA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD1LF_1RE1RA_0RD0RA_---1LA_0RE0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3033_12 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0LB_1RE0RF_1LF0RA_0LB1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0RB_1LE0LF_1RF0LA_0RB1RB_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3033_13 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD0RA_0RE1RD_1LF0LF_1LB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD0LA_0LE1LD_1RF0RF_1RB0RE_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3033_16 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1RD_1RE0RF_1LF0RA_0LB1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1LD_1LE0LF_1RF0LA_0RB1RB_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_3033_18 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD1LA_1LE0LC_0LA1LF_1LC1LD_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D B [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3033_19 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD1RA_1RE0LF_1LF1RD_0RC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LC_1RD1LA_1LE0RF_1RF1LD_0LC1RE_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3033_20 : ~halts (TM_from_str "1RB1RG_0RC0RD_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LD_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_3033_23 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA0LA_1LE1RA_1LF---_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA0RA_1RE1LA_1RF---_0LD0RF_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3033_24 : ~halts (TM_from_str "1RB1RG_0RC0RE_0LD1RB_0RE0LF_1LC1RA_1LD1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_0RD1LB_0LE0RF_1RC1LA_1RD1RF_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [1;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0] [0;1] [0;1] [0;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
