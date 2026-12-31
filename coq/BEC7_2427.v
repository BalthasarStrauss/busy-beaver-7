(* BEC7_2427.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2427) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_00 : ~halts (TM_from_str "1RB0LF_0LC1RE_---1LD_1LA1LC_1LA0RE_0LD1LG_1LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_01 : ~halts (TM_from_str "1RB0LF_0LC1RE_---1LD_1LA1LC_1LA0RE_0LD1LG_1RD0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_02 : ~halts (TM_from_str "1RB0LF_0LC1RE_---1LD_1LA1LD_1LA0RE_0LD1LG_1LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2427_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RA1LD_1LA1LB_1RA0RE_1LG0RC_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [1;0;1;0] (@nil Sym) [0] [1] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD0LB_1LA0RF_1LA0RE_0LG1LC_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD0LB_1LA0RF_1LA0RE_1LG1LC_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RF1LD_0RE0RC_---1RC_0LG0RB_1LA1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RF1LD_0RE0RE_---1RC_0LG0RB_1LA1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RF1LD_1RC0RE_---1RC_0LG0RB_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2427_10 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RA_0LE0RA_1RF0LG_1LE1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LA_0RE0LA_1LF0RG_1RE1LE_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2427_11 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RA_0LE1LB_1RF0LG_1LE1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LA_0RE1RB_1LF0RG_1RE1LE_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2427_12 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LC_0LE0RA_1RF0LG_1LE1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RC_0RE0LA_1LF0RG_1RE1LE_1RC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_13 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1LF_1RE0RD_0LA1LE_1RD0LG_1RB1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2427_14 : ~halts (TM_from_str "1RB0LF_0RC---_1LD1RD_0RE1LA_0RF1RE_1LG0LA_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1RD1LD_0LE1RA_0LF1LE_1RG0RA_1RC0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2427_15 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1LC_1LA1RG_0RG0LC_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1RC_1RA1LG_0LG0RC_1RB0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C C [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2427_16 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1RE0LE_1LF1RD_0LD0LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LG_1LE0RE_1RF1LD_0RD0RA_1LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_18 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_0RG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_0LG1LF_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_19 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RD_1LE1RA_1RB0LE_0RG1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1LD_1RE1LA_1LB0RE_0LG1LF_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2427_20 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RD_0RE---_0RF1RE_1LG0LA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_1RD1LD_0LE---_0LF1LE_1RG0RA_1RB0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2427_21 : ~halts (TM_from_str "1RB0LF_0RC0LG_1LD1RG_1LE0RA_1RC0LE_1RB0RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1RD1LG_1RE0LA_1LC0RE_1LB0LD_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2427_23 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD---_1RE1RD_1LF0RA_0RE1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD---_1LE1LD_1RF0LA_0LE1RB_0RB0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=00001 *)
Lemma bec7_2427_24 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1RE_1LE1RF_1LF---_1RA0LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1LE_1RE1LF_1RF---_1LA0RG_1LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [1] [0] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [0;0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
