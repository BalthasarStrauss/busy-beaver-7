(* BEC7_2472.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2472) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2472_00 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_1LB---_1LF1LG_1RA1LE_0LC0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2472_01 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RE0LD_1RC---_1LF1LG_1RA1LE_0LB0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2472_02 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1LD_1LE0LG_1LF1LC_1RG1LD_0LD1RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2472_03 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1LD_1LE0LG_1LF1LC_1RG1RE_0LD1RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2472_04 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1LD_1LE0LG_1RF1LD_0RC1RA_0LD1RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2472_05 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1LD_1LE1RF_0LF1LB_1RA0LG_0LF1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2472_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD0RB_1RE0LC_1LF1RB_---1LG_1LD1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2472_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_0RE1LG_0LF---_1RA1LA_0LG0LE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2472_08 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RA1LE_0LE0LF_0LG---_0RC1LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2472_09 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1RA1LE_0LE0LF_0LG---_1RA1LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2472_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LE1LD_1LC0LG_0LF---_1RF1RA_0LD1RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_2472_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LE1LD_1LC0LG_1LA0RF_1LF0LG_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2472_12 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_1RE---_0LF1LE_1RA0LG_1RG0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2472_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RE1LD_1LE0LG_1LC0LF_1RA1RE_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2472_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RE1LD_1LE0LG_1RF1LD_---1RA_0LD1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2472_15 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RF1LD_1LE0LF_1LC1LC_0LD0LG_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2472_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RF1LD_1LE0LG_1LC1LC_1RA0LF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2472_17 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LA1LD_1LE---_0LF1LE_1RA0LG_0LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2472_18 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LC1LD_1LE0LG_0LF0LF_1RA1RC_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2472_19 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LC1LD_1LE0LG_0LF1LC_1RA1RC_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_2472_20 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LC0LF_1RD1LG_0LD1LA_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2472_21 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LC0LG_0LF0LF_1RA1RD_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D A [1] [0] [0;0;0;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2472_22 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LC0LG_0LF0RC_1RA1RD_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2472_23 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_1LC0LG_0LF1LC_1RA1RD_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D A [1] [0] [0;0;0;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2472_24 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_1LE---_0LF1LE_1RA0LG_0LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
