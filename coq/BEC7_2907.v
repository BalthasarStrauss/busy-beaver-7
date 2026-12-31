(* BEC7_2907.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2907) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2907_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RD_0LE---_0RG0LF_1RA1LF_1RA0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2907_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LA_1LC0LE_0RA0LF_0LA---_0LF0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2907_04 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1LF_1LE0LC_0LA1LE_1RB---_0LA1LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2907_05 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LB_0LF1LE_1LA1LC_1LF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A B [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2907_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LD_0LF1LE_1LA1LC_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F B [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2907_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD0LE_1LD1RE_0LA0LF_---1LC_1LA1LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2907_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD0LE_1LD1RE_0LA0LF_---1LC_1LA1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=100 *)
Lemma bec7_2907_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA0LE_0RE1LF_1LD1RF_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=100 *)
Lemma bec7_2907_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA0LE_0RE1LF_1LD1RF_0RE---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2907_11 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LC0LD_1LA1LE_---0LF_1LB0RF_1LA0RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2907_12 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LA_1LE0LG_---1LF_0RD0LD_1LA1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2907_13 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_0LE---_0LG0RF_1LG1LC_1RF0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2907_14 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_0LE1RD_1LF0LF_1LA1LD_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2907_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1LA_0LD1LE_0LC0LF_0LG---_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2907_17 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD0LF_1LE1RA_0RA0LF_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RD0RF_1RE1LA_0LA0RF_0LB0RG_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2907_18 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD0RC_1LE1RA_0RA0LF_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LD_1RD0LC_1RE1LA_0LA0RF_0LB0RG_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=001 *)
Lemma bec7_2907_20 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD---_1LE1LA_1LA0LD_0LC1RA_1LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G G [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2907_22 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0LD_1LC0LE_1LA1RA_0RB---_0RD1LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
