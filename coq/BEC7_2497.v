(* BEC7_2497.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2497) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2497_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_0LB1LG_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2497_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_0LG1LB_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2497_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_1LG0LA_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2497_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_1RB0LG_1RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2497_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_1RB0LG_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2497_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RF1LC_0LG1LB_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2497_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE1LF_1RA1LC_1LC0LG_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2497_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE1LF_1RA1LC_1RE1LG_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2497_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_0RE1LG_0LC---_1RA1LC_1RF1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2497_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1LE0LC_0RB0LA_1RG1LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RF0RD_1RE0RC_0LB0RA_1LG1RG_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2497_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1LE0LG_0LB---_1RA1LG_1LF0LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2497_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1RE0LC_1LD1LB_1LE1LG_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1RE1LD_0LF1LG_1RA1LC_---0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1RE1LE_0LF1LG_1RA1LC_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0LD_1RE1LG_0LF---_1RA1LC_0LE1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2497_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF0RD_1LA1LE_1LC0LE_1RF1LG_---0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C A [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2497_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1RE0LC_1RF0RA_---1LG_1LE1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_18 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_0LF---_1LB0LD_1RA1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_0LF---_1LB0LF_1RA1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2497_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_1RC---_1LB0LD_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_1RC---_1LB0LD_1RA1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2497_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_1RC---_1LB0LF_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1LE0LF_1RC---_1LB0LF_1RA1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2497_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1LG1LE_---0LF_0LC0LE_1RC1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
