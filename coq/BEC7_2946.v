(* BEC7_2946.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2946) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2946_01 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1LD_1LB0LF_0RA0RB_0LG---_1LD1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [0] [0] [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2946_02 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1LD_1LB0LF_0RA0RB_0LG---_1RB1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [0] [0] [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2946_03 : ~halts (TM_from_str "1RB1RC_0LC0RF_1RF1LD_1LE---_1RF0LG_1RG0RA_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_1LF1RD_1RE---_1LF0RG_1LG0LA_0LA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2946_04 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RA1LD_1LE1LF_0LB---_0LC1LA_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2946_05 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RD1LC_---1LE_1LF0LF_1RA0LD_0LF0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2946_06 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF1LD_1LE0LF_0RA0LE_1RE0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_1LF1RD_1RE0RF_0LA0RE_1LE0LA_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2946_08 : ~halts (TM_from_str "1RB1RC_0LC0RG_1RF1LD_1LE1LC_0RA0LE_1RE0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_1LF1RD_1RE1RC_0LA0RE_1LE0LA_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2946_09 : ~halts (TM_from_str "1RB1RC_0LC1LE_1LD0RC_1RA0LB_1RC0LF_---0LG_0LF1LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1101 *)
Lemma bec7_2946_10 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RF0LD_1LE1LB_1LA0LE_0RA0RG_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [1;1;0;0] [1;1;0;1] [1;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;1;0;1] [0;1;0;0] [1;1;0;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1101 *)
Lemma bec7_2946_11 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RF0LD_1LE1LB_1LA0LE_0RA0RG_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [1;1;0;0] [1;1;0;1] [1;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;1;0;1] [0;1;0;0] [1;1;0;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1101 *)
Lemma bec7_2946_12 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RF0LD_1LE1LB_1LA0LG_0RA0RA_---0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [1;1;0;0] [1;1;0;1] [1;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;1;0;1] [0;1;0;0] [1;1;0;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1101 *)
Lemma bec7_2946_14 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RG0LD_1LE1LB_1LA0LE_0RA0RA_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [1;1;0;0] [1;1;0;1] [1;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;1;0;1] [0;1;0;0] [1;1;0;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1101 *)
Lemma bec7_2946_15 : ~halts (TM_from_str "1RB1RC_0LC1LF_1RG0LD_1LE1LB_1LA0LE_0RA0RB_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [1;1;0;0] [1;1;0;1] [1;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;1;0;1] [0;1;0;0] [1;1;0;1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1101 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2946_17 : ~halts (TM_from_str "1RB1RC_0LC1RE_---1RD_1LE0LE_1RF0LD_1LA0RG_0RF0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2946_18 : ~halts (TM_from_str "1RB1RC_0LC1RE_0LD1LC_1RA0LE_0LF1LG_---0RC_1LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2946_19 : ~halts (TM_from_str "1RB1RC_0LC1RE_0LD1LC_1RA0LE_0LF1LG_---1RA_1LD0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2946_20 : ~halts (TM_from_str "1RB1RC_0LC1RE_0LD1LC_1RA0LG_1RB1LF_1LD0RB_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2946_21 : ~halts (TM_from_str "1RB1RC_0LC1RF_---1LD_1LE0LG_1RB0RA_0RF0RA_1LD0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0010 *)
Lemma bec7_2946_22 : ~halts (TM_from_str "1RB1RC_0LC1RF_0RG1LD_0LE---_1LF1RE_0RA0LF_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LF_0LG1RD_0RE---_1RF1LE_0LA0RF_1RA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G F [0] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [0] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2946_23 : ~halts (TM_from_str "1RB1RC_0LC1RF_1LD0LC_1LE0RD_1RB---_0LG0RD_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2946_24 : ~halts (TM_from_str "1RB1RC_0LC1RF_1LF0LD_1LE1LG_1LF---_1LA0RF_1LC1LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G F [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
