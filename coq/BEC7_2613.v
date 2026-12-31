(* BEC7_2613.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2613) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_00 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RD_1LE1RA_1RF0LE_0RC---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LD_1RE1LA_1LF0RE_0LC---_0LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_01 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RD_1LE1RA_1RF0LE_0RC0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LD_1RE1LA_1LF0RE_0LC0RD_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_02 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RD_1LE1RA_1RF0LE_0RC1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LD_1RE1LA_1LF0RE_0LC1LB_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_03 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RD_1LE1RF_1RB0LE_1RB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LD_1RE1LF_1LB0RE_1LB0LA_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_04 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RE_0LC1RA_1LF1RA_1RB0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LE_0RC1LA_1RF1LA_1LB0RF_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_05 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RE_0LC1RF_1LF1RA_1RB0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LE_0RC1LF_1RF1LA_1LB0RF_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_06 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RA_0LF0LE_0RA1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LA_0RF0RE_0LA1LA_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_07 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RA_1RB0LE_---1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LA_1LB0RE_---1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_08 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RA_1RB0LE_---1RA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LA_1LB0RE_---1LA_0LE0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_09 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RA_1RB0LE_1RA0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LA_1LB0RE_1LA0RC_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_10 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RE_0LF0LE_0RA1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LE_0RF0RE_0LA1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_11 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RE_1RB0LE_---1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LE_1LB0RE_---1LA_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RE_1RB0LE_1RA0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LE_1LB0RE_1LA0RC_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_13 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RE_1RB0LE_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LE_1LB0RE_1LB1LA_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_14 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RF_1RB0LE_0LF1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LF_1LB0RE_0RF1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_15 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RF_1RB0LE_1RB1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LF_1LB0RE_1LB1LA_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_16 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RF_1RB0LE_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LF_1LB0RE_1LB1LA_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_17 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RG_1RB0LE_---1RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LG_1LB0RE_---1LA_0RF0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_18 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RF_1LE1RG_1RB0LE_---1RA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LF_1RE1LG_1LB0RE_---1LA_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2613_19 : ~halts (TM_from_str "1RB0RG_0RC0LE_0LD1RE_1RE1LF_1LD1RA_1RB0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_0RD1LE_1LE1RF_1RD1LA_1LB0RF_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2613_20 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2613_21 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RA_1LE1RB_0RF1LD_0LD1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LA_1RE1LB_0LF1RD_0RD1LF_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2613_22 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RA_1LE1RB_0RF1LD_0RC1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LA_1RE1LB_0LF1RD_0LC1LF_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2613_23 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RD_1LE---_0RF0LE_0LC1RA_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LD_1RE---_0LF0RE_0RC1LA_0LA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;0] (@nil Sym) [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2613_24 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RF_1LB---_1LD0LE_1RA1LF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LF_1RB---_1RD0RE_1LA1RF_0LA0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;0] (@nil Sym) [0] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
