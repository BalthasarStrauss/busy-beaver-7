(* BEC7_2923.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2923) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2923_00 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RE0RD_1LB1RD_1LF0LF_0RA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LG_1LE0LD_1RB1LD_1RF0RF_0LA0RE_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2923_01 : ~halts (TM_from_str "1RB1RA_0LC1LA_1LF0RD_0RE---_1LB0RD_1RG0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RA_1RF0LD_0LE---_1RB0LD_1LG0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat A F [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2923_02 : ~halts (TM_from_str "1RB1RA_0LC1LF_---1LD_0LE1LG_1RF1LC_0RD0RA_1LA0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [1] [1] [0;1] [1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1;1;1] [1] [1] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2923_05 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LB1LD_0LE1LF_1RF1LC_1RA0LD_---0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1] [1] [1] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2923_06 : ~halts (TM_from_str "1RB1RA_0LC1RA_0LF0RD_0RE---_1LB0RD_1LG1RF_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1LA_0RF0LD_0LE---_1RB0LD_1RG1LF_1LE0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat A G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2923_07 : ~halts (TM_from_str "1RB1RA_0LC1RA_1LF0RD_0RE---_1LB0RD_1RG0LF_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1LA_1RF0LD_0LE---_1RB0LD_1LG0RF_1RA1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat A F [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2923_08 : ~halts (TM_from_str "1RB1RA_0LC1RA_1LF0RD_0RE---_1LB0RD_1RG0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1LA_1RF0LD_0LE---_1RB0LD_1LG0RF_1LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat A F [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2923_09 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LD0LB_1RA1LC_0RF---_0RG1RA_0LB0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2923_11 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RA_1LE0LD_1LF1LD_0RA1RG_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LA_1RE0RD_1RF1RD_0LA1LG_0LC0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2923_15 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1LG_1LE1RC_0LE1LF_1RG0RD_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1RG_1RE1LC_0RE1RF_1LG0LD_0LA0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2923_16 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RC_1LE0LG_0LF1LF_0LA0RD_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LC_1RE0RG_0RF1RF_0RA0LD_0RG0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C G [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2923_18 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RA_1LE1RC_0LF0LE_0RG0LD_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LA_1RE1LC_0RF0RE_0LG0RD_1RF1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2923_19 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RA_1LE1RC_0LF0LE_1RG0LD_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LA_1RE1LC_0RF0RE_1LG0RD_1RG0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2923_21 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RD_1LE1RF_1RB0LE_0LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LD_1RE1LF_1LB0RE_0RA0LG_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2923_22 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RD_1LE1RF_1RB0LE_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LD_1RE1LF_1LB0RE_1RB0LG_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2923_23 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RD_1LE1RF_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LD_1RE1LF_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2923_24 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RF_1LE0RE_1RB0LE_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LF_1RE0LE_1LB0RE_---1LG_0RA0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
