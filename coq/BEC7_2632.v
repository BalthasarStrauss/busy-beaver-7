(* BEC7_2632.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2632) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_0LE1LE_1LF1LE_1RA0LD_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_01 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_0LE1RD_1LF1LE_1RA0LD_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2632_02 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0LE_1RA1LC_0RF0LB_1RE---_1RD0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2632_03 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1LC_1RE0LC_1RE0RF_1RA1RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1RC_1LE0RC_1LE0LF_1LA1LD_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [1;1;1;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [1;1;0;0] [1;1;0;1] [1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2632_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RA_1RF1LE_0LF1LB_1RB1LB_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2632_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RE_1LC0LD_0LA0RF_1RA---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LE_1RC0RD_0RA0LF_1LA---_1LD1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2632_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RA_0RF0LE_1LB1LC_1LE0RC_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2632_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RA_0RF0LE_1LB1LC_1LE0RC_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2632_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RA_0RF0LE_1LB1LC_1LE0RG_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2632_15 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RG_1LB1LE_1LB1LF_0LB---_0RA1RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2632_16 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RA_0RE0LF_1LF---_1LB0LC_1LA0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D G [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_18 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_0LB0RA_0LA1LE_0RC0RF_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_19 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_0LB0RA_0LA1LE_0RC1LF_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_20 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RF_0RF1LE_1RC0LE_0RC1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LF_0LF1RE_1LC0RE_0LC1LA_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_21 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RF_0RF1LE_1RC0LE_0RC1RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LF_0LF1RE_1LC0RE_0LC1LA_---1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_22 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RF_1LF1LE_1RC0LE_0RC1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LF_1RF1RE_1LC0RE_0LC1LA_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_23 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RF_1LF1LE_1RC0LE_0RC1RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LF_1RF1RE_1LC0RE_0LC1LA_---1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2632_24 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RF_1RA1LE_1RC0LE_0RD1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LF_1LA1RE_1LC0RE_0LD1LA_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
