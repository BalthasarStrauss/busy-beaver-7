(* BEC7_2695.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2695) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_00 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE0RA_1LC1RB_1RA0LF_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_01 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LF0RA_0RE0LG_1LC1LE_1RA1LA_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_02 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LF0RD_1LF1LE_1LC0LG_1RA0LC_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_03 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LF0RD_1LF1LE_1LC0LG_1RA1LD_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_04 : ~halts (TM_from_str "1RB1LD_1LC0RB_0RA1LC_0LE0LC_1RA0LF_1LG0RF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_05 : ~halts (TM_from_str "1RB1LD_1LC0RB_0RA1LC_0LE1RB_1RA0LF_1LG0RF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_06 : ~halts (TM_from_str "1RB1LD_1LC0RB_0RE0RA_1LE0LG_0LF1LE_1RA1LA_---0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_07 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RA0RA_1LC0LE_0RF0LG_0LC---_0LF0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_08 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RA0RA_1LC0LE_1RA0LF_0LG0LC_0LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_09 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RA0RA_1LC0LE_1RA0LF_1LG0LC_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_10 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RA0RA_1LC0LE_1RA0LF_1LG0LC_1RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2695_11 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RA1LC_1LC0LE_1RA0LF_1LG0RF_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2695_12 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RD1LB_1LE1RE_0LA1LF_---1LG_0LE1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2695_13 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RD1LB_1LF0RE_0LD0RB_0LA1LG_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2695_14 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RD1LB_1LF1RE_0LF1LB_0LA1LG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2695_15 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RD1LB_1LG1RE_0LF1LB_0LG1LF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2695_16 : ~halts (TM_from_str "1RB1LD_1LC0RC_0LC1LD_1RE0LD_1LA0RF_1RG0RE_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2695_18 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LF1RA_1RG1LA_0RB1LA_0LG---_1RB0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2695_19 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA0LD_1LB1RE_0LC0RF_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA0RD_1RB1LE_0RC0LF_1LB1LG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2695_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA0LD_1LB1RE_0LC0RF_1RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA0RD_1RB1LE_0RC0LF_1LB1LG_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2695_21 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE1RA_1LB0LD_0LC0RF_1RB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE1LA_1RB0RD_0RC0LF_1LB1LG_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2695_22 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE1RA_1LB0LD_0LG0RF_1RB1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE1LA_1RB0RD_0RG0LF_1LB1LC_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2695_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE1RA_1LB0LD_0LG0RF_1RB1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE1LA_1RB0RD_0RG0LF_1LB1LC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2695_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RE1RA_1LB0LD_0LG0RF_1RB1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1LE1LA_1RB0RD_0RG0LF_1LB1LC_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
