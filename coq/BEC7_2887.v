(* BEC7_2887.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2887) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2887_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RC0LD_0LE1LB_1RF1LC_0RG---_0RG1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2887_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RC0LD_0LE1LG_1RF1LC_0RF1RA_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2887_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LF1LD_1LE1RG_0LB0LE_0RD---_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RF1RD_1RE1LG_0RB0RE_0LD---_1LD0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_2887_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1RE_0LA1RE_1LE0LG_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [0] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_2887_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LA_0RA1RE_0LA1RG_1LE0LF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [0] [0] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_0RE0LF_1RA0RA_0LG0LE_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_0RE0LF_1RA0RA_1LG0LE_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_08 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA1LE_0LB0LA_1LG0RF_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_09 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RE1LA_0LE1RA_1LC0LG_---0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_10 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RE1LA_1RB1RC_1RE0LG_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2887_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE0LD_0RB1RB_1RA1LA_0LD0LG_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE0LD_1LC0RE_1RA1LF_---1LG_1LC0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_13 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE0LD_1LC0RE_1RA1LF_0LG1LD_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_14 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE0LD_1LC0RE_1RA1LF_0LG1LD_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_15 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE0RD_1LC1LD_1RA1LA_0RD0LG_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_16 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0LC0RA_1RA1LA_1LC0LG_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_17 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_0LC1LC_1RA1LA_1RC0LG_---0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2887_18 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LG0RD_---1LE_0RA0LF_1LC0LB_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2887_19 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RE0RD_0LF1LE_0LD1RA_1LA0RG_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2887_20 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_0LE---_0RF1LE_1LA0LG_1LF1RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2887_21 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG1LD_1RE---_1LA0LF_0LC1LE_0LE1RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F B [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=110 *)
Lemma bec7_2887_22 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD1LA_1RE1RC_1RF0RG_1RA0LF_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F B [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2887_23 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD1LB_0LE1RE_0LA1LB_1LG1LD_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2887_24 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD1LB_0LG0RE_0LF0RB_1LG---_0LA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
