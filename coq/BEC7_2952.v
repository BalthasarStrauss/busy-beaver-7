(* BEC7_2952.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2952) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2952_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_1RA0LE_1LD0LD_0RF1RG_---1RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E F [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2952_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_1RA0LE_1LD0LD_0RG0RE_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2952_02 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RG1LD_1RA0LE_1RF0LD_0LC---_0RC0RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2952_03 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RG1LD_1RA0LE_1RF0LD_0LC---_0RG0RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2952_04 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LF0RD_1LF1LE_1LC0LG_1RA1LD_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2952_05 : ~halts (TM_from_str "1RB1RC_1LC0RB_0RA0RD_0LB1LE_1LF---_0LD1LG_1RF1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2952_06 : ~halts (TM_from_str "1RB1RC_1LC0RB_0RA0RD_0LB1LE_1LF1LA_0LD1LG_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2952_07 : ~halts (TM_from_str "1RB1RC_1LC0RB_0RF1LD_1LE0LG_1RB0LE_---1RA_0LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D B [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=001 *)
Lemma bec7_2952_08 : ~halts (TM_from_str "1RB1RC_1LC0RD_0LD0LC_1RE0LB_0RF---_1RG1RD_0RA0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [0] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [0;1;0] (@nil Sym) [0] [1] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_10 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RD0LC_0LE0RF_1RA1LB_1RB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LD_1LD0RC_0RE0LF_1LA1RB_1LB1LG_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_11 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RD0LC_0LE0RF_1RF1LB_1RB1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LD_1LD0RC_0RE0LF_1LF1RB_1LB1LG_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2952_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LG0LD_1RA1LF_0LD0RA_1LA1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_0RG0RD_1LA1RF_0RD0LA_1RA1LC_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RG0LD_1RE0LC_0LF0RA_1RA1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LG0RD_1LE0RC_0RF0LA_1LA1RB_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RG0LD_1RE0LD_0LF0RA_1RA1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_0LG0RD_1LE0RD_0RF0LA_1LA1RB_---1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_15 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_0LC1LB_1LF1RA_0RG1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_0RC1RB_1RF1LA_0LG1LF_---1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_16 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB---_1RF0RA_1LG0RG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB---_1LF0LA_1RG0LG_0RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_17 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_0LF0RA_0LG---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_0RF0LA_0RG---_1LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_18 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_0LF0RA_1LF1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_0RF0LA_1RF1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_19 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_0LF0RA_1LG---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_0RF0LA_1RG---_1LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_20 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_0LF0RA_1RG---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_0RF0LA_1LG---_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_21 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_0LF0RA_1RG---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_0RF0LA_1LG---_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_22 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_1LF0RA_0RF0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_1RF0LA_0LF0RG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_23 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_1LF0RA_0RG---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_1RF0LA_0LG---_1LA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2952_24 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB0LC_1LF0RA_1RG---_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB0RC_1RF0LA_1LG---_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
