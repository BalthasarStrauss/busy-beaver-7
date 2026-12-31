(* BEC7_2575.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2575) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2575_00 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RE_0LF0RA_1LC0LG_1RB0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LE_0RF0LA_1RC0RG_1LB0RF_0LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2575_01 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LA_1RB0LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RA_1LB0RF_0LD0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2575_02 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LA_1RB0LF_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RA_1LB0RF_0LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2575_03 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LA_1RB0LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RA_1LB0RF_1RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2575_04 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LF_1RB0LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RF_1LB0RF_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2575_05 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LF_1RB0LF_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RF_1LB0RF_0LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2575_06 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LF_1RB0LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RF_1LB0RF_1RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2575_07 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LG_1RB0LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RG_1LB0RF_0LD0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2575_08 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_0LF0RA_1LC0LG_1RB0LF_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_0RF0LA_1RC0RG_1LB0RF_0LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_09 : ~halts (TM_from_str "1RB0RE_1RC0LA_0RD0LC_1LE1RA_0LF0RG_1RC1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RA_0LD0RC_1RE1LA_0RF0LG_1LC1LG_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2575_11 : ~halts (TM_from_str "1RB0RE_1RC0LB_0RD1RC_1LE1RF_1LB0RB_---1RG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_0LD1LC_1RE1LF_1RB0LB_---1LG_0RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_12 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_---1LB_0LC1RF_1RA1RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_---1RB_0RC1LF_1LA1LG_0LA1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_13 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_---1LB_1LC1RF_1RA1RG_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_---1RB_1RC1LF_1LA1LG_0LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_14 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_---1LB_1LC1RF_1RA1RG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_---1RB_1RC1LF_1LA1LG_0LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_15 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_---1LB_1LC1RF_1RA1RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_---1RB_1RC1LF_1LA1LG_0LA1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_16 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_---1LB_1RD1RF_1RA1RG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_---1RB_1LD1LF_1LA1LG_0LA0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_19 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_0RA1LB_0RG1RF_1RA1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_0LA1RB_0LG1LF_1LA1LD_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_20 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_0RA1LB_1RG1RF_1RA1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_0LA1RB_1LG1LF_1LA1LD_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_21 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_0RG1LB_---1RF_1RA1RD_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_0LG1RB_---1LF_1LA1LD_0LA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2575_23 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_1LA1LB_---1RF_1RA0RG_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD1RA_1RA1RB_---1LF_1LA0LG_0LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2575_24 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1RF_1LE---_1LB0RA_0RG0LB_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_0LD1LF_1RE---_1RB0LA_0LG0RB_1LA0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [1;0;0;1] [1;0;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [0;1;1;1] (@nil Sym) [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
