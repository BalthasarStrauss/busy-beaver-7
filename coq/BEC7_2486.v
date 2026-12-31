(* BEC7_2486.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2486) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=00001 *)
Lemma bec7_2486_01 : ~halts (TM_from_str "1RB0RA_0RC0LD_1RD1LD_0LE0RF_1LF1LB_1RA1LG_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G A [1] [1] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [1;0;1;0;1] (@nil Sym) [1] [1] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2486_02 : ~halts (TM_from_str "1RB0RA_0RC0LE_0RD0LD_1LE1RA_1LF0RC_1LG---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_0LD0RD_1RE1LA_1RF0LC_1RG---_0RB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2486_04 : ~halts (TM_from_str "1RB0RA_0RC0LE_0RD0LD_1LE1RA_1LF0RC_1LG---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_0LD0RD_1RE1LA_1RF0LC_1RG---_1RA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;0;1;1] (@nil Sym) [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_05 : ~halts (TM_from_str "1RB0RA_0RC0LE_0RD0RE_1LE---_0LF0LE_1LG1LB_1RA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2486_06 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD---_1LE1RB_0RF1LD_0RG1RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD---_1RE1LB_0LF1RD_0LG1LF_0RB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2486_07 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD---_1LE1RB_0RF1LD_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD---_1RE1LB_0LF1RD_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_08 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RA_1LB1RC_1LF0LE_0LG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LA_1RB1LC_1RF0RE_0RG0RA_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_09 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RA_1LB1RG_1LF0LE_1LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LA_1RB1LG_1RF0RE_1RF0RA_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_10 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RA_1LE1RC_1LF0LE_0LG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LA_1RE1LC_1RF0RE_0RG0RA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_11 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RA_1LE1RC_1LF0LE_1LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LA_1RE1LC_1RF0RE_1RG0RA_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2486_12 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LB1RD_1RE0RG_1LF0RA_0LB1LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RB1LD_1LE0LG_1RF0LA_0RB1RB_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_13 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RA_0LE1LE_1RC0LE_1LG0LF_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_14 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RA_0LE1LE_1RC0LE_1LG1RG_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_15 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RA_1RD1LE_1RC0LE_1LG0LF_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_16 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RA_1RD1LE_1RC0LE_1LG1RG_0LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=0100 *)
Lemma bec7_2486_17 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD---_1LE0RA_0RG0LF_0LE0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD---_1RE0LA_0LG0RF_0RE0LA_1RD1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;0;1;0] [0;1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2486_18 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1RA_1LE1RC_1LF0LF_1LG0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1LA_1RE1LC_1RF0RF_1RG0RE_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2486_19 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_0RE1RD_1LF0RA_1LG1RB_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD---_0LE1LD_1RF0LA_1RG1LB_0LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2486_20 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE0LC_1LB1LC_1RA---_0LB0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2486_21 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE0LC_1LB1LC_1RA---_0LD0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [0] [1;0;0;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [0;0;0;1] [1;1;0;0] (@nil Sym) [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2486_22 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE0LC_1LB1LC_1RA---_0LD0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2486_24 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LF_1LE0LG_1LB1LC_1RA---_0LB0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.
