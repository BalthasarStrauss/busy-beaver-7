(* BEC7_2989.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2989) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2989_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1RB_1RA0RF_0RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LB_1LA0LF_0LG1RF_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat B C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2989_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1RB_1RA1RF_---0LG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LB_1LA1LF_---0RG_0LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D C [1] [0] [0;0] [0;1] [0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2989_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1RF_1RA0RG_1LC1RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LF_1LA0LG_1RC1LD_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2989_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1RF_1RA0RG_1LC1RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LF_1LA0LG_1RC1LD_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat F C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2989_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG0LD_1LE1RB_1RA0RF_---0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RG0RD_1RE1LB_1LA0LF_---0LB_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2989_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG0LD_1LE1RB_1RA0RF_---0RB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RG0RD_1RE1LB_1LA0LF_---0LB_0RG0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2989_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG0LD_1LE1RB_1RA0RF_---0RB_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RG0RD_1RE1LB_1LA0LF_---0LB_0RG1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat B G [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2989_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG0LD_1LE1RB_1RA0RF_---0RB_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RG0RD_1RE1LB_1LA0LF_---0LB_1LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2989_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LG1LD_1RA0LF_0LE1LB_0LA0RD_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2989_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0RC_1LE0RC_1LC0LF_---1LG_1LE0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2989_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RG_0RF---_1LE1RG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LG_0LF---_1RE1LG_0LD0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2989_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0RG_0RF---_1RG1RG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0LG_0LF---_1LG1LG_0LD0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2989_15 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA1RF_0RB---_0LG0LD_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA1LF_0LB---_0RG0RD_0LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2989_17 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LG1LD_1RA0LF_0LE1LB_0LA0RD_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2989_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LG1LD_1RA0LF_0LE1LB_0LA0RD_0RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A A [0] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2989_20 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RA0RD_1LG0LB_1RF0RE_0LD0RC_---1LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0010 *)
Lemma bec7_2989_21 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RG0LD_1RE1LE_1LF1RC_0RA1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LG0RD_1LE1RE_1RF1LC_0LA1LB_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A E [0] [1] [0;0;0;0] [0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2989_22 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA0RE_0RD0LB_1LB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RC_1LA0LE_0LD0RB_1RB1LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2989_23 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA0RE_0RD0LB_1RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RC_1LA0LE_0LD0RB_1LG1LA_1RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2989_24 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA0RE_0RD0LB_1RG1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RC_1LA0LE_0LD0RB_1LG1LD_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
