(* BEC7_2580.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2580) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2580_00 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LE1LD_1LE1LB_1RA0LC_0RA1RE_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2580_03 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE0LD_1LB1LA_1RA0RF_0RE---_1LA1LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2580_06 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1RD_1RE0LD_1LF0RG_---1LD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1LD_1LE0RD_1RF0LG_---1RD_0LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2580_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0LD_1LB1LG_0LF1LE_1RA0RA_0LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2580_08 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1LD_1LE---_1LC0LF_0LE0RG_1LE0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E A [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2580_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1LD_1LE0RA_1LC0LG_0LE0RD_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2580_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1LD_1LE1LG_1LC0LF_0LE0RD_0RB---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2580_11 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RA1LD_1LE0LE_0LF1LG_1LA0LA_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2580_12 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD0LD_1RA1LE_0LD1LD_1RG1RC_---0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2580_13 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD0LD_1RA1LE_0LD1LD_1RG1RC_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2580_14 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RF1LD_0LE1LG_1LA0LG_1RB1RC_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2580_15 : ~halts (TM_from_str "1RB0RF_0LC0RB_1LA1LD_1LE1LG_1LB0LA_0LA1RA_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2580_16 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RA1LD_1LE1LF_1LB0LC_0LE0LG_1LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2580_17 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RA1LD_1LE1LF_1LB0LC_0LE1LG_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2580_24 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RA1LD_1RE1LD_---1LF_1LG0LG_1RA0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
