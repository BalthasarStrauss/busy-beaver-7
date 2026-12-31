(* BEC7_2733.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2733) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2733_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1RD0RC_0LA0RC_1LF0LG_1LA1LA_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2733_01 : ~halts (TM_from_str "1RB1LE_0RC1RE_0LD0RF_1LE1LB_1LA0LC_1RA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_0RD0LF_1RE1RB_1RA0RC_1LA1LG_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A D [1] [0] [0;1;0] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0] [0;1;1] [0;1;1] (@nil Sym) [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2733_03 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD---_1LA1LE_0RF0RG_1LD1RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD---_1RA1RE_0LF0LG_1RD1LA_0LD0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D D [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2733_04 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD---_1LA1LE_0RF0RG_1LD1RA_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD---_1RA1RE_0LF0LG_1RD1LA_0LD0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D D [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2733_05 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD---_1LA1LE_0RF0RG_1RC1RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD---_1RA1RE_0LF0LG_1LC1LA_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E E [1] [1] [1;1;0] [1;0;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2733_06 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD---_1LA1LE_0RF0RG_1RD1RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD---_1RA1RE_0LF0LG_1LD1LA_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E E [1] [1] [1;1;0] [1;0;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2733_08 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RF_1RA0LG_---1LF_1LG1RF_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD0LF_1LA0RG_---1RF_1RG1LF_0RD1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F D [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2733_12 : ~halts (TM_from_str "1RB1LE_0RC1RE_1RD0RB_1LB0RF_0LA0LF_0LA0LG_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2733_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_0LD0RD_0LE1RG_1LA0LB_0RB1RF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2733_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LE---_1RB0LE_1RA0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RE---_1LB0RE_1LA0LG_0RF1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2733_15 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RA_1LE---_1RB0LE_1RE0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LA_1RE---_1LB0RE_1LE0LG_0RF1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2733_16 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RC_1LA0LA_1LB1RD_---1RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LC_1RA0RA_1RB1LD_---1LG_1LA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B E [1] [1] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2733_17 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RC_1LA1RE_1LB1RG_---1RC_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LC_1RA1LE_1RB1LG_---1LC_1LB0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B E [1] [1] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [1] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2733_18 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RC_1RE0LG_0RG1LA_---0LC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LC_1LE0RG_0LG1RA_---0RC_0RD1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2733_19 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD0LB_1LE0RB_1LF---_0LF0LA_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_0LD0RB_1RE0LB_1RF---_0RF0RA_1LB0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B F [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [0;0;0] [0;1;1] [0] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2733_20 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RB_0LE0LA_0LD1RF_0RB---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LB_0RE0RA_0RD1LF_0LB---_1LD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2733_21 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RB_0LE0LA_0LD1RF_0RB---_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LB_0RE0RA_0RD1LF_0LB---_1LF0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2733_22 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RE_1RA0LF_1LF1RE_0LD1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LE_1LA0RF_1RF1LE_0RD1LC_---0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E F [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
