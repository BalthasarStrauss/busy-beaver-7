(* BEC7_2518.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2518) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2518_00 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0LC_1LE1RF_1LC1RA_1LE1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD0RC_1RE1LF_1RC1LA_1RE1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2518_01 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD0LC_1LE1RF_1LC1RA_1RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD0RC_1RE1LF_1RC1LA_1LB1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2518_02 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0RD_0RE---_1LA1RG_1RC0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1LE0LD_0LE---_1RA1LG_1LC0RA_0LE1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2518_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0RD_0RE1LG_1LA1RD_1RC0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LC_1LE0LD_0LE1RG_1RA1LD_1LC0RA_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2518_04 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD0LC_1LE1RD_1LC0RA_1RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD0RC_1RE1LD_1RC0LA_1LG1LA_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2518_05 : ~halts (TM_from_str "1RB0RA_1RC0RA_0RD1RE_1LE0RB_0LF1RG_1LC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_0LD1LE_1RE0LB_0RF1LG_1RC0RE_1RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2518_06 : ~halts (TM_from_str "1RB0RB_1LC0LA_0RD0LC_0LB1RE_1RF0RF_0RA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RA_0LD0RC_0RB1LE_1LF0LF_0LA1LG_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=0100 *)
Lemma bec7_2518_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_---0LD_0LE0LD_1RE0RA_1RG1LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_---0RD_0RE0RD_1LE0LA_1LG1RG_1LA1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A D [1] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2518_08 : ~halts (TM_from_str "1RB0RB_1RC0LB_0RD1RC_1LE1RF_1LB1LC_---1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RB_0LD1LC_1RE1LF_1RB1RC_---1LG_1RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2518_09 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD1RB_1LA0LD_1LC0RF_1RG---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD1LB_1RA0RD_1RC0LF_1LG---_0LC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2518_10 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD0LA_---1LE_1LF0LE_0RA0LC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD0RA_---1RE_1RF0RE_0LA0RC_1LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2518_11 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LC0RD_1RE---_0LF1LE_1RF1LG_0LE1RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2518_12 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0LE_1RE1LD_0LF1LF_---0LG_1RA0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2518_13 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD0RG_1RD1LE_0LF1RA_0LD1LF_1RF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2518_14 : ~halts (TM_from_str "1RB0RB_1RC0RA_0RD0RG_0LE1RA_0LF1LE_1RF1LD_1RE---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2518_15 : ~halts (TM_from_str "1RB0RB_1RC0RA_0RD1LA_0LD1LE_1LG0LF_0LE---_1RA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [0] [1] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;0] [0;1] [0] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=1000 *)
Lemma bec7_2518_16 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0RE_1LF0LE_1LC0LB_1RB1LG_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F A [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2518_17 : ~halts (TM_from_str "1RB0RB_1RC0RB_0LD1RC_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=011 *)
Lemma bec7_2518_18 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LA1RF_1LE1RA_1LF---_0LG0LD_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LD_1RA1LF_1RE1LA_1RF---_0RG0RD_1LC0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2518_19 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RE_1RB1LC_1RG0LD_1RA1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LE_1LB1RC_1LG0RD_1LA1LA_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2518_20 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RE_1RB1LC_1RG0LD_1RA1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD1LE_1LB1RC_1LG0RD_1LA1LA_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2518_21 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0LE_1LE1RC_0RF1LD_1LG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_1LD0RE_1RE1LC_0LF1RD_1RG1LF_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2518_22 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LD0LD_0RA0LE_1RD1LF_1LG---_1LA0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [1] [0] [0;1;1;0] [0;0;1;0] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] [0;0;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2518_23 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD0RC_0LE1LD_1RB0LF_1LA0LA_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2518_24 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0LA_---1LE_0LG0LF_1LG0LF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0RA_---1RE_0RG0RF_1RG0RF_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
