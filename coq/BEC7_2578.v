(* BEC7_2578.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2578) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2578_00 : ~halts (TM_from_str "1RB0RE_1RC1LG_0RD0RC_0LE0RA_0LF---_1RB1LF_1RB0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2578_01 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD0RA_0LA---_1RF0RF_1LG1RE_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RG_1LD0LA_0RA---_1LF0LF_1RG1LE_1RB0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2578_02 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD0RC_0RE---_0LF0LA_1LF1LA_1LB0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2578_03 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD1RG_0LF0LE_0RA1LD_1RA1LF_1RF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2578_04 : ~halts (TM_from_str "1RB0RE_1RC1RC_1RD0RC_0LE0RA_1LG0LF_1LA1RE_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2578_05 : ~halts (TM_from_str "1RB0RE_1RC1RD_0LB0LA_1LE0LD_1RF1LB_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0RB0RA_1RE0RD_1LF1RB_1LA1LG_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2578_06 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0LA_1LE0LD_1RF1LB_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD0RA_1RE0RD_1LF1RB_1LA1LG_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2578_07 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0RE_0RF0LE_0LA0LD_1RG---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD0LE_0LF0RE_0RA0RD_1LG---_1LB1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2578_08 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0RE_0RF0LE_0LA0LD_1RG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD0LE_0LF0RE_0RA0RD_1LG---_1LB1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2578_09 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD0RF_0LE0RB_0LF---_0LA1LG_0RC1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2578_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD0LC_1LE1RA_0LB0RF_1LC1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_0LD0RC_1RE1LA_0RB0LF_1RC1RG_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2578_16 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0RG_1LE0LD_1LF1LD_1LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD0LG_1RE0RD_1RF1RD_1RA0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2578_17 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LA_0LE1LD_0LF1LD_0RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RA_0RE1RD_0RF1RD_0LG1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2578_18 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RB_0LF0LE_1LF0LD_1LA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1LB_0RF0RE_1RF0RD_1RA0LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=8 qL=0 d1=0100 *)
Lemma bec7_2578_19 : ~halts (TM_from_str "1RB0RE_1RC1RF_1RD---_0LE1LF_1RF1LD_1LG0LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1LD---_0RE1RF_1LF1RD_1RG0RD_0LA1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 8%nat A E [0] [0] [0;1;1;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;1;0;0] [1;1;1;0] (@nil Sym) [0] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2578_20 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC1LD_1RB1RA_1LF1RE_0LC0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC1RD_1LB1LA_1RF1LE_0RC0LA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2578_21 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0RA_0RC1RE_1LD1LF_0LE1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RD0LA_0LC1LE_1RD1RF_0RE1RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2578_22 : ~halts (TM_from_str "1RB0RE_1RC1RG_0RD0LC_1LE0RF_1LC1RF_1RE1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0LD0RC_1RE0LF_1RC1LF_1LE1RA_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2578_23 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD---_1LF1LE_0LF0LC_1LG1LA_1LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2578_24 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0RA_0LE1LD_1LF1LD_0RC1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0LA_0RE1RD_1RF1RD_0LC1RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.
