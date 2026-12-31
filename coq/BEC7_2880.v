(* BEC7_2880.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2880) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_00 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD---_1LE1RA_0RD0LB_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD---_1RE1LA_0LD0RB_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_01 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD---_1LE1RF_0RD0LB_0RG1RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD---_1RE1LF_0LD0RB_0LG1LF_0RB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_02 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD---_1LE1RF_0RD0LB_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD---_1RE1LF_0LD0RB_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_03 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD---_1LE1RF_0RF0LB_0RG1RD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD---_1RE1LF_0LF0RB_0LG1LD_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_04 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD---_1LE1RF_0RF0LB_0RG1RD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD---_1RE1LF_0LF0RB_0LG1LD_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_05 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD1RF_1LE---_0RF0LB_0RG1RC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD1LF_1RE---_0LF0RB_0LG1LC_0RB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_06 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD1RF_1LE---_0RF0LB_0RG1RC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD1LF_1RE---_0LF0RB_0LG1LC_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2880_07 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LA0RB_1RA1RE_0LA0LG_0RF1LE_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_08 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD---_1LE1RB_0RF1LD_0RG1RF_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD---_1RE1LB_0LF1RD_0LG1LF_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2880_14 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD0RB_1LE0LA_0LG1LB_1RC1LF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_18 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD---_1RE0RG_1LF0RA_0RE1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD---_1LE0LG_1RF0LA_0LE1RB_0RB0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_20 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD---_1RE1RD_1LA0RA_0RE0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD---_1LE1LD_1RA0LA_0LE0RG_0RB0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2880_21 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD---_1RE1RD_1LA0RA_0RE0LG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD---_1LE1LD_1RA0LA_0LE0RG_0LE0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2880_23 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD0RB_1RE1RE_1LA1RC_0RE0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD0LB_1LE1LE_1RA1LC_0LE0RF_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2880_24 : ~halts (TM_from_str "1RB1LF_0RC0LG_1RD1RF_1RE1LA_0LC0RE_1LG0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RG_1LD1LF_1LE1RA_0RC0LE_1RG0LD_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
