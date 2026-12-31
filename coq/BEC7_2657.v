(* BEC7_2657.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2657) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=010 *)
Lemma bec7_2657_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1LE_1RF1LE_0RA0LC_0RG0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD1RE_1LF1RE_0LA0RC_0LG0LD_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A D [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;1;0] (@nil Sym) [0] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=00101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2657_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_0LC0RD_1LE0RG_1RA1RE_---1RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0RC0LD_1RE0LG_1LA1LE_---1LD_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat G C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2657_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0LC_1RE1RA_0LF0RG_---1LG_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0RC_1LE1LA_0RF0LG_---1RG_1RC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_05 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE0LD_1LB1LA_1RF0RG_1RB0RG_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_06 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE0LD_1LB1LF_1RF0RG_1RB0RG_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2657_07 : ~halts (TM_from_str "1RB1LB_0LC0LB_1RE0RD_1LC---_0LG0RF_0RE1RC_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RB_1LE0LD_1RC---_0RG0LF_0LE1LC_1RG1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2657_10 : ~halts (TM_from_str "1RB1LB_0LC0RB_0LE0RD_1LE1LG_1RF0LG_0RA1LF_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F B [1] [0] [0;0;0] [1;0;1] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;1] [1;1;1] [1;0;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2657_11 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RA1LD_1LE1LF_1LB0LC_0LE0LG_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2657_12 : ~halts (TM_from_str "1RB1LB_0LC0RB_1RD0RD_1LE---_0RA0LF_1RA0LG_1LD0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=001 *)
Lemma bec7_2657_13 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RB_0LG0LE_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [1;0;1] [0;0;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=001 *)
Lemma bec7_2657_14 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RB_0LG0LE_---1LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [1;0;1] [0;0;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=001 *)
Lemma bec7_2657_15 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RB_1LG0LE_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [1;0;1] [0;0;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=001 *)
Lemma bec7_2657_16 : ~halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RB_1LG0LE_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [1;0;1] [0;0;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_17 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1LC_1RE0LF_1RE1RA_1LB0LG_1LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_18 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1LC_1RE0LF_1RE1RA_1LB1LG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_19 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1LC_1RE0LF_1RE1RA_1LE0LG_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_20 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1LC_1RE0LF_1RE1RA_1LE1LG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_21 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1LC_1RE0LG_0LF1RA_---1RD_1LB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_22 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1LC_1RE0LG_0LF1RA_---1RD_1LB1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2657_23 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LD1LC_1RE0LE_1RF1LG_---1RA_1LE1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2657_24 : ~halts (TM_from_str "1RB1LB_0LC0RF_0LD1LC_1RE0LG_1RE1RA_---1RA_1LB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
