(* BEC7_2459.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2459) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=0011 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0011 *)
Lemma bec7_2459_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF1LD_0LE---_1LC1LE_1RG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RF1RD_0RE---_1RC1RE_1LG0RB_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F C [0] [1] [1;0;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [1;0;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2459_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE1LB_1LA---_1RA0RB_0RD0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2459_03 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RD0LC_0LB1RE_1RF---_0LA0RB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LD0RC_0RB1LE_1LF---_0RA0LB_1RF1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2459_04 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0RD_1RF1LB_0LF0LD_1LG---_0LD1RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2459_05 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RE0LD_0LB1LA_---1RF_1LC0RF_0LE1RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2459_06 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RC0LB_0LE0RB_1RF0LD_0RF1RG_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2459_08 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_0LF0LG_1LC0LA_---1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2459_09 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_0LF0LG_1LC0LE_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2459_10 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_0LF0LG_1RA0LA_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2459_11 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RD1LB_1RA0RD_0LF0LG_1RA0LE_---1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2459_13 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RE0LD_1RC0RD_1LF1RD_---0LA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RF_1LE0RD_1LC0LD_1RF1LD_---0RA_1RB0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C G [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1001 *)
Lemma bec7_2459_14 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LD0RD_0RA1RE_1LF1RC_---1LB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RG_0RD0LD_0LA1LE_1RF1LC_---1RB_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [1] [1;0;1;1] [1;0;0;1] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2459_15 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LA1RD_1LF0LE_0RB1LD_1LA---_0RD0RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2459_16 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LA1RD_1LF0LE_0RB1LD_1LG---_1RB0RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2459_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LG1RD_1LF0LE_0RB1LD_1LG---_1RB0RE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2459_19 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_0RB1LG_1RF1RE_1LD0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_0LB1RG_1LF1LE_1RD0LC_---1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2459_20 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1LB0LC_0RA0RF_---1RG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1RB0RC_0LA0LF_---1LG_0LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2459_21 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1LB0LC_1LD1RF_---1RG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1RB0RC_1RD1LF_---1LG_0LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2459_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RF0LD_1RE0LC_0LB0RA_1RD0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LF0RD_1LE0RC_0RB0LA_1LD0LD_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2459_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RF0LD_1RE0LC_1RB0RA_1RD---_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LF0RD_1LE0RC_1LB0LA_1LD---_0LC0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2459_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RF0LD_1RE0LC_1RB0RA_1RD---_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LF0RD_1LE0RC_1LB0LA_1LD---_0LC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
