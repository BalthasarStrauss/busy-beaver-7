(* BEC7_2692.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2692) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2692_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_0RE1LG_0LF1LF_1LA---_0LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2692_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG---_0LC0LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2692_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA0LE_---0RF_1RG0RF_0LC0LF") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2692_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_---1RG_0LC1LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2692_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_1RG1LF_0LC0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2692_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---0RF_1RG1RG_0LC0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2692_06 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_---1RF_0LF1LG_0RC0RE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2692_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1LA_1LE1RF_---1LF_0LG0LD_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2692_08 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD0LC_0LE0RD_0RF0LC_1RG---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RD0RC_0RE0LD_0LF0RC_1LG---_1LA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;1;0;0] [0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2692_09 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LD1RD_0LE0RD_0RF0LC_1RG---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_1RD1LD_0RE0LD_0LF0RC_1LG---_1LA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;1;0;0] [0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=010 *)
Lemma bec7_2692_10 : ~halts (TM_from_str "1RB1LD_0RC0RC_1RD0RF_1LE0LG_1LA0LD_1RC1LB_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E F [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2692_11 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD1LA_0LE0RB_1LF1LD_1LA0LG_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;0;0;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [0;0;0;1] [1;1;0;1] (@nil Sym) [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2692_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0RG_1LA0LD_1LD1RF_1RE0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD0LG_1RA0RD_1RD1LF_1LE0LB_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat E D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2692_14 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RB_1LA0LF_1RC0RE_0RG1LG_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2692_15 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD0RG_1LA0LD_1LD1RF_1RE0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LE_1LD0LG_1RA0RD_1RD1LF_1LE0LB_---1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2692_18 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LC0LD_1RE1LF_1LF0LF_---1LA_0RB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2692_21 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD0RF_1RA0LE_0LD1RC_1LE1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD0LF_1LA0RE_0RD1LC_1RE1LF_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F D [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2692_22 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD0RF_1RA0LE_0LD1RC_1LE1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD0LF_1LA0RE_0RD1LC_1RE1LF_1RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F D [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2692_23 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RA_1LE0RD_1RF1LB_0LE1RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD1LA_1RE0LD_1LF1RB_0RE1LD_---0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=01011 *)
Lemma bec7_2692_24 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA0RF_1RC0RD_1RB1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1RD1LE_0RA0LF_1LC0LD_1LB1RC_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D D [0] [1] [0;1;1;1;1] [0;1;0;1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;0;1;1] [1;1;1;0;1] [1] [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
