(* BEC7_2999.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2999) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2999_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RA1LD_0LC0LE_1LC0RB_1RG---_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_0LA1RD_0RC0RE_1RC0LB_1LG---_0LC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [0] [0] [1;0] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0] [1;1] [1;0] (@nil Sym) [0] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2999_04 : ~halts (TM_from_str "1RB1RF_0LC1RF_---0LD_1LE0LA_1LA1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2999_05 : ~halts (TM_from_str "1RB1RF_0LC1RF_0LD0RB_1LE0LA_1LA1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2999_06 : ~halts (TM_from_str "1RB1RF_0LC1RF_0LD1LC_0LE0LD_1LF0RA_1RA1LG_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C F [1] [1] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2999_07 : ~halts (TM_from_str "1RB1RF_0LC1RF_0RA0LD_1LE0LA_1LA1LG_0RB1RF_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2999_08 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RA0LD_1LE0LA_0LC1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2999_09 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RA0LD_1LE0LA_1LC1LG_0RA1RF_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2999_10 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RB0LD_1LE0LA_1LC1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2999_11 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RF0LD_1LE0LA_1LC1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2999_12 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LA0LD_1LE0LA_1RF1LD_0RA1RF_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2999_13 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LF0LD_1LE0LA_1RA1LD_0RA1RF_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2999_14 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LF0LD_1LE0LA_1RF1LD_0RA1RF_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2999_15 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RA0LD_1LE0LA_1RA1LD_0RA1RF_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2999_16 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RA0LD_1LE0LA_1RF1LD_0LG1RF_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2999_17 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RA0LD_1LE0LA_1RF1LD_0RA1RF_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2999_18 : ~halts (TM_from_str "1RB1RF_0RC---_0RD---_1LE1LF_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD---_1RE1RF_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2999_19 : ~halts (TM_from_str "1RB1RF_0RC---_0RD---_1LE1RF_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD---_1RE1LF_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2999_20 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0LG_1LE1RA_1LC1RA_0RD1LE_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD0RG_1RE1LA_1RC1LA_0LD1RE_1RF0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2999_21 : ~halts (TM_from_str "1RB1RF_0RC---_0RD1LA_1LE1RC_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD1RA_1RE1LC_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2999_22 : ~halts (TM_from_str "1RB1RF_0RC---_1LB0RD_1LE1LF_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RB0LD_1RE1RF_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2999_23 : ~halts (TM_from_str "1RB1RF_0RC---_1LB0RD_1LE1RA_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RB0LD_1RE1LA_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2999_24 : ~halts (TM_from_str "1RB1RF_0RC---_1LB0RD_1LE1RF_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RB0LD_1RE1LF_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
