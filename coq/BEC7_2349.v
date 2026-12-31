(* BEC7_2349.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2349) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_00 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RA_1RF1RC_1LA0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LA_1LF1LC_1RA0LG_0RD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_01 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RA_1RF1RC_1LA0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LA_1LF1LC_1RA0LG_0RD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_02 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RA_1RF1RC_1LA1RG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LA_1LF1LC_1RA1LG_1LF1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_03 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RA_1RF1RC_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LA_1LF1LC_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_04 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RF_0LF1RC_1LA1RG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LF_0RF1LC_1RA1LG_1LF1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_05 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RF_1RF1RC_1LA0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LF_1LF1LC_1RA0LG_0RD0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_06 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RF_1RF1RC_1LA0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LF_1LF1LC_1RA0LG_0RD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2349_07 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LA_1RE0RF_1RF1RC_1LA0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RA_1LE0LF_1LF1LC_1RA0LG_0RD1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_08 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1LD_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1RD_0LD1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_09 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1LD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1RD_0LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_10 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1LD_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1RD_0LD1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_11 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1LD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1RD_0LD1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_12 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1LD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1RD_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_13 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1LG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1RG_0LD1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_14 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1RD_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1LD_0LD1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_15 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1RD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1LD_0LD1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_16 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1RD_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1LD_0LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_17 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1RD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1LD_0LD1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_18 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RD_1LB1RF_1RG1RD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LD_1RB1LF_1LG1LD_0LD1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_19 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RF_1LB1RF_1RG1RD_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LF_1RB1LF_1LG1LD_0LD1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_20 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RF_1LB1RF_1RG1RD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LF_1RB1LF_1LG1LD_0LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_21 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1LF_0RD1LD_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1RF_0LD1RD_1LF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_22 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1LF_0RD1RD_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1RF_0LD1LD_1LF1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_23 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1RF_1LF1RD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1LF_1RF1LD_0LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2349_24 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LC_0RE1RG_1LB1RF_1LG1LD_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RC_0LE1LG_1RB1LF_1RG1RD_0LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
