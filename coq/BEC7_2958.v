(* BEC7_2958.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2958) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2958_03 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD1LE_0RE1LB_0RB0RF_---1RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD1RE_0LE1RB_0LB0LF_---1LG_1LA1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2958_04 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD1RE_1RF1LB_0LF0RC_1RA0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD1LE_1LF1RB_0RF0LC_1LA0RG_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2958_05 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD1RE_1RG1LB_0LE0LF_---0RD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD1LE_1LG1RB_0RE0RF_---0LD_1LA0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2958_06 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RG_---0LE_1LF0LE_1RG1LD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB0LG_---0RE_1RF0RE_1LG1RD_1LA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2958_08 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0RF_0LE0RG_1LF0LE_1RA1LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD0LF_0RE0LG_1RF0RE_1LA1RB_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [0;1;1;1] (@nil Sym) [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2958_09 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RC_1RA0LE_0LC1LB_---0LG_0LF1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2958_10 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_---1LE_1RC0LE_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_---1RE_1LC0RE_0LG1LA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2958_11 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_---1LE_1RC0LE_1RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_---1RE_1LC0RE_1LG1LA_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2958_12 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_0RC1LE_1RC0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_0LC1RE_1LC0RE_0LG1LA_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2958_13 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_0RF1LE_1RC0LE_0RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_0LF1RE_1LC0RE_0LG1LA_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2958_14 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_1RB1LE_1RC0LE_0RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_1LB1RE_1LC0RE_0LG1LA_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2958_15 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RG_0RF1LE_1LD0LE_---1RA_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LG_0LF1RE_1RD0RE_---1LA_1RD0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2958_16 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RG_0RF1LE_1LD0LE_---1RA_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LG_0LF1RE_1RD0RE_---1LA_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2958_17 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0LF_0RG1LE_1RC0LE_---1RD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0RF_0LG1RE_1LC0RE_---1LD_0LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=001 *)
Lemma bec7_2958_18 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RF_0RA0LE_1LC1RD_0RB0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LF_0LA0RE_1RC1LD_0LB0RC_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F D [0] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;0;0] (@nil Sym) [0] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=011 *)
Lemma bec7_2958_19 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD1RF_1LE1LD_1LF0LE_1LB0RA_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E B [0] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2958_21 : ~halts (TM_from_str "1RB1RC_1RC0RG_0RD0LE_1LE0RA_1LF0LE_1LC1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_0LD0RE_1RE0LA_1RF0RE_1RC1RA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A F [0] [1] [0;0;1;1] [0;0;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2958_22 : ~halts (TM_from_str "1RB1RC_1RC0RG_0RD0LG_0RE---_1LE0LF_1LA0LF_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_0LD0RG_0LE---_1RE0RF_1RA0RF_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2958_23 : ~halts (TM_from_str "1RB1RC_1RC0RG_0RD1RC_0RE---_1LE0LF_1LA0LF_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_0LD1LC_0LE---_1RE0RF_1RA0RF_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2958_24 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LB0LE_0LA0RC_1LD0RF_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_1RB0RE_0RA0LC_1RD0LF_1LG---_1LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
