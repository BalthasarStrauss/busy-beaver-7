(* BEC7_2532.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2532) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2532_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE1LD_0LB0LD_0RG0RF_1RB---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE1RD_0RB0RD_0LG0LF_1LB---_1RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2532_01 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE1LD_0LB0LD_0RG0RF_1RB---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE1RD_0RB0RD_0LG0LF_1LB---_1RF0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2532_02 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE1LD_0LB0LD_1RG0RF_1RB---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE1RD_0RB0RD_1LG0LF_1LB---_1RA0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2532_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RF0LD_1RE0LG_0RA---_1LA1RD_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LF0RD_1LE0RG_0LA---_1RA1LD_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_04 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE0RD_---1RE_1LF0LG_0RB1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE0LD_---1LE_1RF0RG_0LB1LF_0RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2532_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE1LD_0LC1LD_0RE0LF_0RG0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE1RD_0RC1RD_0LE0RF_0LG0RG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2532_06 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE1LD_0LC1LD_0RF0LG_0RA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE1RD_0RC1RD_0LF0RG_0LA0RE_---0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2532_07 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE1LD_0LC1LD_0RF1LG_0LC0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE1RD_0RC1RD_0LF1RG_0RC0LA_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2532_08 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE1LD_0LC1LD_0RF1LG_0RC0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE1RD_0RC1RD_0LF1RG_0LC0LA_---1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2532_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE1LD_0LC1LD_0RF1LG_0RD0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE1RD_0RC1RD_0LF1RG_0LD0LA_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2532_10 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE1LD_0LC1LD_1RF0LF_---0LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE1RD_0RC1RD_1LF0RF_---0RG_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2532_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LG1LD_0RE1LD_---1LF_0LC0RA_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RG1RD_0LE1RD_---1RF_0RC0LA_0LF1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_12 : ~halts (TM_from_str "1RB0RC_1LC1RB_---0RD_1RE0LD_0RF0LG_1LG1RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_---0LD_1LE0RD_0LF0RG_1RG1LG_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_13 : ~halts (TM_from_str "1RB0RC_1LC1RB_---0RD_1RE0LD_0RF1LB_1LG1RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_---0LD_1LE0RD_0LF1RB_1RG1LG_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_14 : ~halts (TM_from_str "1RB0RC_1LC1RB_---0RD_1RE0LD_0RF1RB_1LG1RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_---0LD_1LE0RD_0LF1LB_1RG1LG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_15 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0RD_1RE0LD_0RF0LG_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0LD_1LE0RD_0LF0RG_1RC1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_16 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0RD_1RE0LD_0RF1LB_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0LD_1LE0RD_0LF1RB_1RC1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_17 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0RD_1RE0LD_0RF1RB_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0LD_1LE0RD_0LF1LB_1RC1LG_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2532_18 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LF1RD_1RA0RE_0LF0RG_0RB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RF1LD_1LA0LE_0RF0LG_0LB0RF_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2532_19 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LF1RD_1RA0RE_0LF1RG_0RB0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RF1LD_1LA0LE_0RF1LG_0LB0RF_---1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2532_20 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LF1RD_1RA0RE_1LC0RG_0RB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RF1LD_1LA0LE_1RC0LG_0LB0RF_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2532_21 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LF1RD_1RA0RE_1LC1RG_0RB0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_1RF1LD_1LA0LE_1RC1LG_0LB0RF_---1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_22 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RD1LA_1LE0LA_---1LF_1LG0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LC_1LD1RA_1RE0RA_---1RF_1RG0RF_0LA0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0011 *)
Lemma bec7_2532_23 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LG1LD_1LA1LF_---1RF_0RA0LC_1LD0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [0] [1] [0;1;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;0;1;1] [1;1;0;0] (@nil Sym) [0] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2532_24 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD0RD_1RE0LD_0RF1RE_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD0LD_1LE0RD_0LF1LE_1RC1LG_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
