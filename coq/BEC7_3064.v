(* BEC7_3064.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3064) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_3064_00 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LA_0LE0LG_0RC1LF_1LG1LD_0LB0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_3064_01 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LD_1LE0RD_0LB0LF_1LC0LC_0LA1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E D [1] [0] [0;0;1;1] [1;1;1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [1;1;1;1] [1;0;1;1] [1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3064_02 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RB_1LE0RG_1LA0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD1LB_1RE0LG_1RA0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_3064_03 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RG_1LF1LE_1LD0RF_1RG0LD_0RB0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [1] [0] [1;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0] [1;1;1] [0;0;1] [1;1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_3064_04 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0RA0LE_0LD1LF_1RG1LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0LA0RE_0RD1RF_1LG1RG_1RD0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=11110 *)
Lemma bec7_3064_05 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0RG0LE_1RD1LF_0LD1LE_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0LG0RE_1LD1RF_0RD1RE_1RA1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C E [1] [0] [0;1;1;1;0] [1;1;1;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;0] [1;1;1;1;0] [1;1;1;0;1] [1;0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3064_06 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RC_0RF0LE_0LD1LE_1RG1RC_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LC_0LF0RE_0RD1RE_1LG1LC_1LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3064_07 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LG_0LD0LE_1RF1LE_1RG0RD_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RG_0RD0RE_1LF1RE_1LG0LD_1LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3064_08 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LG_1LE0RC_1LA0LF_0LE1LD_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RG_1RE0LC_1RA0RF_0RE1RD_0LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_3064_09 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RA_1LE1RF_1LF0LE_0LG0LD_1RG0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D C [0] [1] [1;1;0;1] [1;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0] [1] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=0110 *)
Lemma bec7_3064_10 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RA_1LE1RF_1LF0LE_0LG0LG_1LA0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E B [0] [1] [0;1;1;1] [0;1;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [0] [1] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3064_11 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1LB_1LE0RG_1LA0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD1RB_1RE0LG_1RA0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3064_12 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RB_1LE0RG_1LA0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LB_1RE0LG_1RA0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=00100 *)
Lemma bec7_3064_13 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RG_0RE0LG_1LF1RD_0LG0RF_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LG_0LE0RG_1RF1LD_0RG0LF_1LA1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [1] [0;1;1;0;0] [0;0;1;0;0] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0;0] [0;0;1;0;0] [1;1;0;0;1] [0;0;1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3064_14 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RG_1LE0RC_0LG0LF_0LE1RD_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LG_1RE0LC_0RG0RF_0RE1LD_0LA0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3064_15 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_0RE0RA_0LF0RD_1LG0LF_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_0LE0LA_0RF0LD_1RG0RF_1LB1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [0;1;1;1] (@nil Sym) [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3064_16 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LG_0RE0RA_0LF0RD_1LF1LG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RG_0LE0LA_0RF0LD_1RF1RG_0RB0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [0;1;1;1] (@nil Sym) [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=010 *)
Lemma bec7_3064_17 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RE_1RD0LC_0LF0RB_1LG1RF_1LA1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3064_18 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LC_1RE1RA_0LF0RG_1LC1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RC_1LE1LA_0RF0LG_1RC1RG_0RB0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0111 *)
Lemma bec7_3064_19 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LE0LD_0LF0RE_0RA1LC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1RE0RD_0RF0LE_0LA1RC_0RD0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;0] [0;1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;1;1;1] [0;0;1;1] (@nil Sym) [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0111 *)
Lemma bec7_3064_20 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RG_1LE0LD_0LF0RE_0RA1LC_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD1LG_1RE0RD_0RF0LE_0LA1RC_1RG0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;0] [0;1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;1;1;1] [0;0;1;1] (@nil Sym) [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_3064_21 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LG0LE_0LD0RA_0RC1RB_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_0RG0RE_0RD0LA_0LC1LB_0RA1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3064_22 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0RF1LC_0LG1RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0LF1RC_0RG1LA_0RD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3064_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0RF1LC_0LG1RA_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0LF1RC_0RG1LA_0RD1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3064_24 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0RG1LC_1RC1RA_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0LG1RC_1LC1LA_0RG0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
