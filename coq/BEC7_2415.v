(* BEC7_2415.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2415) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_03 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RF_1RE---_0RF1LG_1LD1RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LF_1LE---_0LF1RG_1RD1LA_1RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_04 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RF_1RE---_0RF1LG_1LG1RA_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LF_1LE---_0LF1RG_1RG1LA_1RA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_05 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RF_1RE---_1RF1LG_1LG1RA_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LF_1LE---_1LF1RG_1RG1LA_0LA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD0RF_1RE---_1RF1LG_1LG1RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD0LF_1LE---_1LF1RG_1RG1LA_1RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=11 *)
Lemma bec7_2415_08 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1RG_0RD0LA_0RE1RF_1LB0LB_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F D [0] [0] [0;0] [1;1] [0;0] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=001 *)
Lemma bec7_2415_09 : ~halts (TM_from_str "1RB0LE_1RC0LG_0LD0RA_0LB1RE_1LA1LF_1LA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0RD0LA_0RB1LE_1RA1RF_1RA0RC_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A A [0] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;1;0] (@nil Sym) [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2415_10 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RE_1LB1RF_0LF0RC_1LA---_0LB1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_11 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RG_1RE1LA_0RF1LD_1LD---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD0LG_1LE1RA_0LF1RD_1RD---_0RE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_12 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RG_1RE1LA_1RF1LD_0LC---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD0LG_1LE1RA_1LF1RD_0RC---_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_13 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RG_1RE1LA_1RF1LD_1LD---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD0LG_1LE1RA_1LF1RD_1RD---_0RE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2415_14 : ~halts (TM_from_str "1RB0LE_1RC0LG_0RD0RG_1RE1LA_1RF1LD_1LD---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_0LD0LG_1LE1RA_1LF1RD_1RD---_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2415_18 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RE_1RA0LA_1RF1LG_1RG---_1LC0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2415_19 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RF_1RA0LA_1RF1LF_1RG1LG_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2415_20 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RF0LA_0RC1LD_1RG---_1LC0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2415_21 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RF0LA_0RD1LD_1RG---_0LE0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2415_22 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RF0LA_0RF1LD_1RG---_1LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2415_23 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RF0LA_1RD1LD_1RG---_0LC0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2415_24 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD1LC_1RF0LA_1RF1LD_0RG---_1LB1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
