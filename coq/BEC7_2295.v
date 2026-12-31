(* BEC7_2295.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2295) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2295_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RF_1RB1LE_0LE1LD_1RG0RF_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LF_1LB1RE_0RE1RD_1LG0LF_1LA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2295_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RA_1LG0LE_1LD0LF_0LD1RE_1RB1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G B [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2295_02 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RB_1LE1RE_1RG0LF_1LA1LD_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1LD0LB_1RE1LE_1LG0RF_1RA1RD_1LC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2295_03 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RA_1LE0RG_1LC0LF_1LD0LF_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1LD1LA_1RE0LG_1RC0RF_1RD0RF_0RB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2295_04 : ~halts (TM_from_str "1RB---_1RC0RD_0LD0RC_1RA1LE_1LG1LF_0LC0LE_1LB0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2295_05 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RB_0RB0RE_1LF1RA_1LG0LF_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0RD1LB_0LB0LE_1RF1LA_1RG0RF_1RC0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C G [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2295_06 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LG_0RE1RA_1LF0RE_1RG0LF_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0RG_0LE1LA_1RF0LE_1LG0RF_1RC1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2295_07 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RA_1RE0RE_1LF1LE_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LA_1LE0LE_1RF1RE_0LG0RF_0RE1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [0] [1] [0;1] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] (@nil Sym) [0] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2295_08 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0RE_1RE0RA_1LF1RD_0RG0LF_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD0LE_1LE0LA_1RF1LD_0LG0RF_0RE1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2295_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RB_1RF0LE_0LD1LC_1LG0RG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LB_1LF0RE_0RD1RC_1RG0LG_0LD0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=8 qL=0 d1=0100 *)
Lemma bec7_2295_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RG_0RA0LE_0LD0LF_0RB0RA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LG_0LA0RE_0RD0RF_0LB0LA_1LF0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 8%nat B D [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;0;1;0] [0;1] [0] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2295_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RA_0RE0LD_1LF1RG_0LC0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LA_0LE0RD_1RF1LG_0RC0LG_1LF1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2295_12 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0RD_0LA1RE_1LF1LA_0LG0LF_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0RD0LD_0RA1LE_1RF1RA_0RG0RF_1LG0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2295_13 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LC_1LE1RF_1LC1RG_1LA0RF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RC_1RE1LF_1RC1LG_1RA0LF_1LE1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2295_14 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LG_1LE0RC_1LF0RG_1RC0LF_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RG_1RE0LC_1RF0LG_1LC0RF_1LA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2295_15 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0LG_1LE1RG_1LF0RG_1RC0LF_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD0RG_1RE1LG_1RF0LG_1LC0RF_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2295_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LG1RB_0RF0RA_0LC0RE_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1RG1LB_0LF0LA_0RC0LE_0LD0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2295_17 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1RF0LE_1LF1RA_1LC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1LF0RE_1RF1LA_1RC1LG_0LA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2295_18 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LD_1LF1RB_1LD0RG_1RC0LF_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RD_1RF1LB_1RD0LG_1LC0RF_1LA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_2295_19 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RB_1LB1RA_0RB1RF_1LG0LF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LB_1RB1LA_0LB1LF_1RG0RF_0LC0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B F [1] [0] [0;0;0;0] [0;1;0;1] [0;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_2295_20 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_1LE0LD_0LC0RF_0RA1LB_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1LD1LG_1RE0RD_0RC0LF_0LA1RB_1RD0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D D [1] [0] [1;1;0;0;0] [0;1;0;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0;0] [0;1;0;0;0] [1;1;0;0;1] [0;1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2295_21 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RA_0RB1LE_1RC0LE_0RG1RF_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0RD0LA_0LB1RE_1LC0RE_0LG1LF_1RG1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2295_22 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_1RB1LE_1LG1LF_0LG1LA_1LC0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2295_23 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1LG_1RA0LE_1LC0LD_0RG0RF_0RA1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2295_24 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1LG1RE_0LG0RF_0RE0RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_1RG1LE_0RG0LF_0LE0LA_0LD0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
