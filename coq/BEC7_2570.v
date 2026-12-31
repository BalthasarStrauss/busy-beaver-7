(* BEC7_2570.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2570) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2570_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RB0LD_1RA0LC_1RF1LG_1LD1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0LB0RD_1LA0RC_1LF1RG_1RD1LE_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2570_01 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA1LC_1LC0RD_1RC0LF_1LG0LD_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=010 *)
Lemma bec7_2570_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LD_1LE0LF_1RA0RG_1LD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RD_1RE0RF_1LA0LG_1RD1LC_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A F [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2570_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE0LD_1LB0LD_0LF0RG_0RF1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE0RD_1RB0RD_0RF0LG_0LF1LA_1RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2570_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE0LD_1LB0LD_0LF0RG_0RF1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE0RD_1RB0RD_0RF0LG_0LF1LA_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2570_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RF0LD_1RA0LC_1RB0LG_1RD---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LF0RD_1LA0RC_1LB0RG_1LD---_0LC0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2570_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RF0LD_1RA0LC_1RB0LG_1RD---_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LF0RD_1LA0RC_1LB0RG_1LD---_0LC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2570_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RF0LD_1RA0LC_1RB0LG_1RD0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LF0RD_1LA0RC_1LB0RG_1LD0LD_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2570_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RF0LD_1RA0LC_1RB0LG_1RD0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LF0RD_1LA0RC_1LB0RG_1LD0LF_---0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2570_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0RA0LF_1RF1LA_1LG0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0LA0RF_1LF1RA_1RG0RA_---1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2570_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0RA0LG_0RF1LA_1LB0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0LA0RG_0LF1RA_1RB0LC_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2570_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0RA0LG_0RF1LA_1LB0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0LA0RG_0LF1RA_1RB0LF_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2570_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0RA0LG_0RF1LA_1LB0RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0LA0RG_0LF1RA_1RB0LF_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2570_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA0LA_1RA0RF_0LC1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA0RA_1LA0LF_0RC1LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2570_15 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1RA1LF_1RD---_0RG1RC_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1LA1RF_1LD---_0LG1LC_0LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2570_16 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1RA1LF_1RD1RG_0RB1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1LA1RF_1LD1LG_0LB1LC_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=010 *)
Lemma bec7_2570_17 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LF0LD_1LE0LF_1RA0RG_1LD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RF0RD_1RE0RF_1LA0LG_1RD1LC_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2570_18 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RD1LB_1RF0LE_1RG0LC_0LG---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LD1RB_1LF0RE_1LG0RC_0RG---_1LA0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=1000 *)
Lemma bec7_2570_19 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RD0RA_---1RF_1RG1LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1LD0LA_---1LF_1LG1RG_1LA1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2570_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RD1LB_---0RE_1LF0RD_1LG1RA_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0LD1RB_---0LE_1RF0LD_1RG1LA_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A G [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2570_21 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1LE1LC_1LA1RG_1RB0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1RE1RC_1RA1LG_1LB0LF_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2570_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RA1LC_0RF0RG_1LB1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1LA1RC_0LF0LG_1RB1LA_---1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2570_23 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1RA0RE_0RF1RD_1RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1LA0LE_0LF1LD_1LB0RG_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2570_24 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1RA0RE_0RF1RD_1RB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1LA0LE_0LF1LD_1LB0RG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
