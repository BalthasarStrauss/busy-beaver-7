(* BEC7_3000.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3000) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3000_00 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LF_1RE0LD_1LC1LA_0RG1RD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1RF_1LE0RD_1RC1RA_0LG1LD_0LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3000_01 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1LF_1RE0LD_1LC1RD_0RG1RD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1RF_1LE0RD_1RC1LD_0LG1LD_0LC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3000_02 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RA_1RE0LD_1LF1RD_0RB1LG_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LA_1LE0RD_1RF1LD_0LB1RG_0LC1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3000_03 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RA_1RE0LD_1LF1RD_0RG1LG_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LA_1LE0RD_1RF1LD_0LG1RG_0LC1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_04 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_0RE0LD_0LA1LC_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_0LE0RD_0RA1RC_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_05 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_0RE0LD_0LA1LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_0LE0RD_0RA1RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_06 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LD0LE_1RB0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RD0RE_1LB0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_07 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LD0LE_1RB0LE_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RD0RE_1LB0RE_0RC0LG_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_08 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LD0LE_1RB0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RD0RE_1LB0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_09 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LD0LE_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RD0RE_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_10 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE---_1RB0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE---_1LB0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_11 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE---_1RB0LE_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE---_1LB0RE_0RC0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_12 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE---_1RB0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE---_1LB0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_13 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE---_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE---_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_14 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE0LA_0RD0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE0RA_0LD0RE_0RC0LG_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_15 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE0LA_0RD0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE0RA_0LD0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_16 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE0LF_0RD0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE0RF_0LD0RE_1LB0LG_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_17 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE0RB_1RC0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE0LB_1LC0RE_0RC0LG_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_18 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE0RB_1RC0LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE0LB_1LC0RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_19 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE0RG_1RB0LE_0LC0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE0LG_1LB0RE_0RC0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_20 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE0RG_1RB0LE_1RB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE0LG_1LB0RE_1LB0LD_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_21 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE1RA_1RB0LE_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE1LA_1LB0RE_0RD0LG_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_22 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE1RA_1RB0LE_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE1LA_1LB0RE_0RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_23 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE1RE_1RB0LE_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE1LE_1LB0RE_0RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3000_24 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RA_1LE1RE_1RB0LE_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LA_1RE1LE_1LB0RE_0RD0LG_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
