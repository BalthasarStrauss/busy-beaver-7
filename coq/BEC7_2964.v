(* BEC7_2964.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2964) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_00 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RF0LD_0RE0LC_1RA1RG_1LC1RB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_1LF0RD_0LE0RC_1LA1LG_1RC1LB_---1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_01 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RG0LD_0RE0LF_1RA0RC_1RB0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_1LG0RD_0LE0RF_1LA0LC_1LB0RD_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2964_02 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0LE0LF_1RA0RF_0RG0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0RE0RF_1LA0LF_0LG0RD_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_03 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RF_0RG0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LF_0LG0RD_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_04 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RF_1RB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LF_1LB1LG_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_05 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RF_1RG0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LF_1LG0RD_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_06 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RF_1RG0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LF_1LG0RD_1RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_07 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RG_1RB0LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LG_1LB0RD_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_08 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RG_1RB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LG_1LB0RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_09 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA0RG_1RB0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA0LG_1LB0RD_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_10 : ~halts (TM_from_str "1RB1RD_1LC0RC_0LE0LD_0RE0LF_1RA1RG_1RB0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LC_0RE0RD_0LE0RF_1LA1LG_1LB0RD_---1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2964_11 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LD0LC_1RE0LB_0RF0RA_0RG1RB_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D A [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_12 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RD0LC_0LE0RF_1RA1LB_1RB0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LD_1LD0RC_0RE0LF_1LA1RB_1LB0LG_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_13 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LG0LD_1RE0LC_0LF0RA_1RA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_0RG0RD_1LE0RC_0RF0LA_1LA1RB_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LG0LD_1RE0LD_0LF0RA_1RA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_0RG0RD_1LE0RD_0RF0LA_1LA1RB_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2964_15 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA1LB_0LF1LE_---0RB_0LA1LG_1LF1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_16 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RE0LD_1RE0LG_0LF0RA_1RA1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LE0RD_1LE0RG_0RF0LA_1LA1RB_---0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_17 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RE0LD_1RE1RG_0LF0RA_1RA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LE0RD_1LE1LG_0RF0LA_1LA1RB_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=00001 *)
Lemma bec7_2964_18 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF0LD_1RA0LG_1RC---_1RA0RC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LF0RD_1LA0RG_1LC---_1LA0LC_1RC1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E C [0] [1] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [1;1;1;1;0] (@nil Sym) [0] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_19 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RG0LD_1RE0LC_0LF0RA_1RA1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LG0RD_1LE0RC_0RF0LA_1LA1RB_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2964_20 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_0LB0RG_1RA---_1LB0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RE0RD_0RB0LG_1LA---_1RB0LA_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A B [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2964_21 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LC_1RE0LB_---0RA_0RG0LB_0RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D A [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2964_22 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_1RE0LC_1RG0RA_---0RA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1RC_1LE0RC_1LG0LA_---0LA_1RB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [1] [1] [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_23 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RB_0LE0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LB_0RE0LG_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2964_24 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RB_0LE1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LB_0RE1LG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
