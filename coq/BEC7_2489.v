(* BEC7_2489.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2489) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2489_00 : ~halts (TM_from_str "1RB0RA_0RC1LC_0LD1LF_0LE0LG_0LF1LC_1RA1LA_---0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2489_01 : ~halts (TM_from_str "1RB0RA_0RC1LC_0LD1LF_0LE0LG_0LF1LC_1RA1LA_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=10001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2489_03 : ~halts (TM_from_str "1RB0RA_0RC1LE_0LD0LF_1LE1LG_0RA0LC_1RE---_1LA0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2489_04 : ~halts (TM_from_str "1RB0RA_0RC1LE_0LD1LF_1LE1LG_0RA0LC_1RA---_1LA0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A A [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2489_05 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD1RD_1LE1RA_1RB0LE_0RG1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD1LD_1RE1LA_1LB0RE_0LG1LF_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2489_06 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD1RF_1LE1RG_1RB0LE_---1RA_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD1LF_1RE1LG_1LB0RE_---1LA_1RD1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2489_07 : ~halts (TM_from_str "1RB0RA_0RC1LG_1RD1RA_1LE1RC_1LF0LE_0LG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RG_1LD1LA_1RE1LC_1RF0RE_0RG0RA_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2489_08 : ~halts (TM_from_str "1RB0RA_0RC1RA_0RD0LB_1LE0RB_1LF---_0LF0LG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_0LD0RB_1RE0LB_1RF---_0RF0RG_1LB1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [0] [0] [0;0;0] [0;1;1] [0;0;0] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2489_09 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0RB_0LD1LE_1LF1LG_0LA---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0LB_0RD1RE_1RF1RG_0RA---_0RB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [0] [0] [0;0] [0;1] [0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2489_10 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0RB_0LD1LE_1LF1LG_0LA---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0LB_0RD1RE_1RF1RG_0RA---_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [0] [0] [0;0] [0;1] [0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2489_11 : ~halts (TM_from_str "1RB0RA_0RC1RB_1RD1RE_1LC1RG_0RA1LF_0LE0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1LD1LE_1RC1LG_0LA1RF_0RE0RF_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2489_12 : ~halts (TM_from_str "1RB0RA_0RC1RB_1RD1RF_1LE1RG_0LF0LE_0RA1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1LD1LF_1RE1LG_0RF0RE_0LA1RE_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C E [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2489_13 : ~halts (TM_from_str "1RB0RA_0RC1RC_0LD1RA_1LE1LD_---0LF_1LG1LE_1RA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2489_14 : ~halts (TM_from_str "1RB0RA_0RC1RD_0LD---_1RE1LF_1LD1LA_0RG0LF_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LD_0RD---_1LE1RF_1RD1RA_0LG0RF_0RB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2489_15 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LD1RE_1LE0LA_1LG0RF_---0LC_1RA0LB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2489_16 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RD_1LE1RA_0LF0LE_1RG0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD1LD_1RE1LA_0RF0RE_1LG0RD_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2489_17 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD---_1LD0LE_1LF0RD_1RA1LE_1RB1RF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2489_18 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RF_1LE1RG_1RB0LE_---1RA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1LF_1RE1LG_1LB0RE_---1LA_1RB1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2489_19 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RF_1LE1RG_1RB0LE_---1RA_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1LF_1RE1LG_1LB0RE_---1LA_1RD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2489_20 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RF_1LE1RG_1RB0LE_---1RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1LF_1RE1LG_1LB0RE_---1LA_1LD0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2489_21 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RF_1LE1RG_1RB0LE_---1RA_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1LF_1RE1LG_1LB0RE_---1LA_1LD0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2489_22 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RF_1LE1RG_1RB0LE_---1RA_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1LF_1RE1LG_1LB0RE_---1LA_1LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2489_23 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_0LE0LD_0LF1LE_1RG0LA_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2489_24 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_1RE0LF_---1RA_1LC1LG_1LC0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
