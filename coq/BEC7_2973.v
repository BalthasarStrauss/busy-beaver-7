(* BEC7_2973.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2973) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2973_00 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF1LF_0LB0LG_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2973_01 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF1LF_0LG0LF_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2973_02 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF1LF_1LG0LF_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2973_03 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1LF1LG_0LB0LF_0LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2973_04 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1RA1LF_0LB0LG_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2973_05 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0LE_1RA1LF_1LG0LF_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2973_06 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB0RE_0LA0LF_1LG---_1LB0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2973_07 : ~halts (TM_from_str "1RB1RD_1RC1LD_1RD0RC_0LE1LF_---1LA_0LD1LG_0LA1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2973_08 : ~halts (TM_from_str "1RB1RD_1RC1LD_1RD0RC_0LE1LF_---1LA_0LD1LG_0LA1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2973_09 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0RC_0LB---_1LG1LF_0LG0LD_1LC0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2973_10 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0RC_1LA1LD_1LB1RF_1RE0LG_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2973_11 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0RC_1LB0LF_1LB0RF_0LA0LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11000 *)
Lemma bec7_2973_12 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD1RG_0LE1LB_1RF0RA_1LD0LF_---0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B G [1] [1] [1;1;0;0;1] [1;1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0;1] [1;1;0;0;0] [1;1;0;0;1] [1] [1] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2973_13 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA0RC_1LE0LD_1LB0LF_0LG1LD_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2973_15 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RC_0LE1LG_---1RF_0LD0LA_1LF1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2973_16 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD0RC_0LE1LF_---1LF_1LG1LA_0LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2973_17 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD0RC_0LE1LF_0LG1LA_0LA1RG_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=0101 *)
Lemma bec7_2973_18 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA0LD_1LE0RA_1LC1LF_0LG0RC_---0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D B [0] [1] [1;1;0;1] [0;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [0;1;0;1] [0;1;1;0] (@nil Sym) [0] [1] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=0101 *)
Lemma bec7_2973_19 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA0LG_1LE---_1LC1LF_0LC0RC_1LE0RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G B [0] [1] [1;1;0;1] [0;1;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2973_21 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LD0RG_1LG0LE_---1LF_1LD0LF_1LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2973_23 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LD0LA_0RG0LB_1LF---_1LG0LF_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RD0RA_0LG0RB_1RF---_1RG0RF_1LA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G G [0] [1] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] G G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2973_24 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LD0RG_0RG0LB_1LF---_1LG0LF_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RD0LG_0LG0RB_1RF---_1RG0RF_1LA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G G [0] [1] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] G G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
