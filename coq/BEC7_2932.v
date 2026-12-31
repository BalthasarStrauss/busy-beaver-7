(* BEC7_2932.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2932) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2932_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RE1LD_0RE1LE_1LG1RF_---0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0LE1RD_0LE1RE_1RG1LF_---0RD_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2932_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RE1LD_1RE1LE_1LG1RF_---0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0LE1RD_1LE1RE_1RG1LF_---0RD_0LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2932_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LC1LD_0RA0LE_1RC1RF_0LD---_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_1RC1RD_0LA0RE_1LC1LF_0RD---_1LE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2932_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RA0LD_0RE1LF_1LB---_0RC0RD_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_1LA0RD_0LE1RF_1RB---_0LC0LD_1LF1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G C [0] [1] [1;1;1;0;1] [1;0;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] (@nil Sym) [0] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2932_04 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RG1LD_1LE0RF_1RB0LE_0LC1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LG1RD_1RE0LF_1LB0RE_0RC1LC_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2932_05 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RG1LD_1LE0RF_1RB0LE_0LF1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LG1RD_1RE0LF_1LB0RE_0RF1LC_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2932_06 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RD1LB_1RG0LE_0LF---_1RC0LE_1LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 7%nat B G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2932_07 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RD1RB_1RG0LE_0LF---_1RC0LE_1LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 7%nat B G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2932_08 : ~halts (TM_from_str "1RB1RA_1LC1LB_1LD1RC_1RE0LB_---0RF_0RA0RG_0RE1RF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D F [1] [0] [0;0;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=0101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0011 *)
Lemma bec7_2932_11 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LG0LD_1RE0LE_0LF0RA_0LE1LB_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [1] [1;0;1;1] [0;0;1;1] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [1;0;1;1] [0;0;1] [1] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2932_13 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_0RA---_0LF0RA_1RB1LG_0LC0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B B [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2932_18 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_1RB---_0LF0RA_1RB1LG_0LC0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B B [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2932_22 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_1RB1LF_0LD0RA_0LC0LG_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B B [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2932_23 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_1RB1LF_0LD0RA_0LC1LG_0LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B B [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
