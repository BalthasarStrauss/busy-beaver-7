(* BEC7_2479.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2479) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_00 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA0LD_1RC1LE_1LF0LB_1RG0RD_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_01 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA0LD_1RC1LE_1RF0LB_1RG1LF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2479_02 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA0LD_1RE1LF_0RB---_0LE0LB_1LG1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2479_03 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RA0LD_1RE1LF_0RB---_0LE0LF_1LG1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2479_04 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1LD_1LC0LF_---1LF_0LD1RG_0RC1RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2479_05 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1LD_1LC0LF_---1RA_0LD1RG_0RC1RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2479_06 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RF1LD_1LE0LF_1LC1LC_0LD0LG_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D A [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_07 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RF1LD_1LE1LB_0LB---_0LG0RA_0LE1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_08 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RF1LD_1LE1LB_0LB---_1RF0RA_0LE1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_09 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RF1LD_1LE1LB_0LB---_1RF0RA_0LE1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_10 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RF1LD_1LE1RB_0LB---_1RF0RA_0LE1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_11 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RG1LD_1LE1LB_0LF---_0LC0RA_1RF1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_12 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RG1LD_1LE1LB_0LF---_0LC0RA_1RF1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2479_13 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RG1LD_1LE1RB_0LF---_0LC0RA_1RF1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2479_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE0RG_1RF1LB_1RA1LG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2479_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_---0LD_1LE0RG_1RF1LB_1RE1LG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2479_16 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_0LE1LE_1RA1LF_1RC0LG_0LE0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F A [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2479_17 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE0LD_1LC0RE_1LF0LG_1RA1LE_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2479_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE0LD_1LC0RE_1LF0LG_1RA1LE_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2479_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LE0LD_1LC0RG_1LF0LG_1RA1LE_1LF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2479_20 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LF1RD_1LE1LG_1LF0LD_1RA1LE_---1LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2479_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB0LE_0LF1RC_0LG---_0RC0LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2479_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LF0LE_0LG---_0RC1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2479_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LB1LF_1LA---_1RA1LG_1RC0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2479_24 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LG_1RB1LF_1LD0LF_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G A [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
