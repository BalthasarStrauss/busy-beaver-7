(* BEC7_2498.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2498) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1LG1LE_---0LF_0LC0LF_1RC1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1LG1LE_0LF0LE_1RD---_1RC1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2498_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1LG1LE_1LF0LE_1LD---_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1LG1LE_1LF0LE_1LD---_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_1LG1LE_1LF0LE_1LD---_1RC1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2498_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE1RE_0LC0RF_0RG1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE1LE_0RC0LF_0LG1RB_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2498_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE1RE_0LC1LC_0RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE1LE_0RC1RC_0LG0LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2498_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF0LD_1LE1RE_0LC1LC_0RG1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LF0RD_1RE1LE_0RC1RC_0LG1RB_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2498_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_1LE0LF_0LF---_1LB0LD_1LA1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2498_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_1LE0LF_0LF---_1LB0LF_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2498_10 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LF1LD_0LE0RA_0LF---_0LG0LB_1RA1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0;1;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;1;1;0] [0;1;1;1] [0;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2498_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE0LD_1LC0LF_1RA0RG_1RC1LF_1RB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2498_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE0LD_1LC0LF_1RA1RG_1RC1LF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=01 *)
Lemma bec7_2498_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE0LD_1LC1LF_1RA1LG_---0LE_1LE0RC") c0.
Proof. solve_becpos7_vm 5000%N 7%nat G A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2498_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LG0LD_1LE1LF_1RA0LF_1RA1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_0RG0RD_1RE1RF_1LA0RF_1LA1RC_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E C [1] [1] [1;0;1] [0;0;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2498_17 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RD1LB_0RE1RD_1RA0LF_1RG1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_0LD1RB_0LE1LD_1LA0RF_1LG1RB_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B B [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2498_18 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LC_1RB0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RC_1LB0LF_0RC1LG_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2498_19 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB1RF_1RB0RF_0LC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB1LF_1LB0LF_0RC0LG_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2498_20 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB1RF_1RB0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB1LF_1LB0LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_21 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_0LF0RA_0LA1LG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_22 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_0LF0RA_0LG1LF_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_23 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_0LF0RA_0LG1LF_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2498_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_0LF0RA_1LG1LF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
