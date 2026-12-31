(* BEC7_2949.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2949) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_00 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD1RA_1LE1LB_1LE1RD_---1LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_0LD1LA_1RE1RB_1RE1LD_---1RG_1RC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_01 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD1RA_1LE1LB_1LE1RF_---1LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_0LD1LA_1RE1RB_1RE1LF_---1RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_02 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD1RA_1LE1RA_0LE1RF_1LG---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_0LD1LA_1RE1LA_0RE1LF_1RG---_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_03 : ~halts (TM_from_str "1RB1RC_0RC1RF_0RD1RC_1LE1RA_0LE1RF_1LG---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_0LD1LC_1RE1LA_0RE1LF_1RG---_1RC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2949_04 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RB_1LE0LD_1RF1LC_1RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LB_1RE0RD_1LF1RC_1LG1LA_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0111 *)
Lemma bec7_2949_05 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RE_0LE1LB_1RA1LB_1RG1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LE_0RE1RB_1LA1RB_1LG1RG_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [0] [1] [0;1;0;1] [0;1;1;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2949_06 : ~halts (TM_from_str "1RB1RC_0RC1RG_0LD0RE_1LA1RA_1LF1RE_0LF0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0RD0LE_1RA1LA_1RF1LE_0RF0LC_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2949_07 : ~halts (TM_from_str "1RB1RC_0RC1RG_0LD0RE_1LA1RA_1LF1RE_0LF0RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0RD0LE_1RA1LA_1RF1LE_0RF0LC_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_08 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LD1RE_1LC1LF_1LB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RD1LE_1RC1RF_1RB0RF_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_09 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LD1RE_1RC1LF_1LB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RD1LE_1LC1RF_1RB0RF_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_10 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE1LB_1LE0LF_1LC0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE1RB_1RE0RF_1RC0RF_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_11 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE1LB_1LE0LF_1LC0LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE1RB_1RE0RF_1RC0RF_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_12 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE1LB_1LE0LF_1LC0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE1RB_1RE0RF_1RC0RF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_13 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE1RA_1LE0LF_1LC0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE1LA_1RE0RF_1RC0RF_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_14 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE1RA_1LE0LF_1LC0LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE1LA_1RE0RF_1RC0RF_---1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2949_15 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD1RA_1LE1RA_1LE0LF_1LC0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_0LD1LA_1RE1LA_1RE0RF_1RC0RF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0111 *)
Lemma bec7_2949_17 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RE_0LE1LF_1RA1LB_---0LC_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LE_0RE1RF_1LA1RB_---0RC_1LB1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [0] [1] [0;1;0;1] [0;1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;1] [0;1;1;1] [0;1;1;0] (@nil Sym) [0] [1] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0111 *)
Lemma bec7_2949_18 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RE_0LE1LF_1RA1LB_---0LC_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LE_0RE1RF_1LA1RB_---0RC_1LF1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [0] [1] [0;1;0;1] [0;1;1;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2949_23 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RD1RC_0RE---_1LE0LF_1LA0LF_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_0LD1LC_0LE---_1RE0RF_1RA0RF_1LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2949_24 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LE1LD_0LC1RE_1LB0LF_---0LC_1RA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] [0;1] [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
