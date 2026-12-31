(* BEC7_2513.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2513) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_00 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RE0LF_1RE0RB_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2513_01 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0LD_0RB0RG_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2513_02 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0LD_0RB1LF_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2513_03 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0LD_0RB1RB_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_04 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0RD_---1LB_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_05 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0RD_1LC1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_06 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0RD_1LG1LB_1RA0LF_1LG0RD_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_07 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0RD_1RA1LB_1RD0LF_1LG0RF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_08 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE0RD_1RB1LB_1RD0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_09 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LE1LD_0RD1LC_1RA0LF_1LG0RF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2513_10 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LF0LD_1RE0RE_0LA---_1RA0LG_1LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2513_11 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LF0LD_1RE1LG_0LA---_1RA0LG_1LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2513_12 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LF0LD_1RE1RB_0LA---_1RA0LG_1LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_13 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LF0RD_0LA1LE_1LC---_1RA0LG_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_14 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RD1LC_0LA1LE_0LF---_1RA0LG_1LD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_15 : ~halts (TM_from_str "1RB0RB_1LC0RB_0RD1LC_0LE1LD_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2513_17 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LF1LA_0RB1RE_0RB1RA_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LD_0RF1RA_0LB1LE_0LB1LA_0RC1RG_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=001 *)
Lemma bec7_2513_18 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD1LB_1RA1RG_0RF0LB_1LD1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD1RB_1LA1LG_0LF0RB_1RD1LD_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [0] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [0;1;0] (@nil Sym) [0] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2513_19 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD1LC_1RA0LF_1LC0RE_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2513_21 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LG1LD_1LE1RD_0RF1RA_---1LC_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RG1RD_1RE1LD_0LF1LA_---1RC_0LD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2513_22 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LG1LD_1LE1RD_1RF1RA_---0LA_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RG1RD_1RE1LD_1LF1LA_---0RA_0LD0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2513_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RA0LD_0LC1LB_1RB0RF_0LC0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1LA0RD_0RC1RB_1LB0LF_0RC0LG_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2513_24 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RA0LD_0LC1LB_1RB0RF_0LC1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1LA0RD_0RC1RB_1LB0LF_0RC1LG_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
