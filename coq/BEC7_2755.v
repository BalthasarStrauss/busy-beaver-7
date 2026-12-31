(* BEC7_2755.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2755) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2755_00 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LC_1RE---_1LA0RE_---1LG_1LE0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2755_01 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LC_1RE0RA_1LA0RE_1LG1LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2755_02 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LC_1RE1LB_1LA0RE_---1LG_1LE0RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat G E [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2755_03 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LC_1RE1LC_1LA0RE_---1LG_1LE0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2755_04 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LC_1RE1LC_1LA0RE_---1LG_1LE1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G E [1] [0] [0;0;0;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2755_05 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD0LC_1RE1LG_1LA0RE_---1LC_1LE0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2755_06 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RE0LD_1RC0LC_1LA0RE_---1LG_1LA0LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G E [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2755_07 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RE0LD_1RC0LC_1LA0RE_---1LG_1LE0LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2755_08 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RE0LD_1RC0LD_1LA0RE_---1LG_1LE0LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2755_09 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RE0LD_1RC0LG_1LA0RE_---1LG_1LE0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G E [1] [0] [0;0;0;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2755_10 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RE0LD_1RC1RB_1LA0RE_---1LG_1LE0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E E [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2755_11 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RF0LD_1LE1LG_0LC---_1LA0RF_0LB0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2755_12 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RF0LD_1LE1LG_0LC---_1LA0RF_0LE0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2755_14 : ~halts (TM_from_str "1RB1LF_0LC1RC_1RF1LD_1RE1LC_0RE0RC_1LA0LG_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2755_15 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_0RG0RE_1RB0RE_0LC0LA_---1RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2755_16 : ~halts (TM_from_str "1RB1LF_0LC1RE_0LG0LD_1LA---_0RA0RE_1LA0LB_1RD0LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2755_17 : ~halts (TM_from_str "1RB1LF_0LC1RE_0LG0LD_1LA---_0RA0RE_1LA0LB_1RE0LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2755_18 : ~halts (TM_from_str "1RB1LF_0LC1RE_0LG0LD_1LA---_0RA0RE_1LA0LB_1RF0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2755_19 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA0RD_1RE1LC_0LA0RE_1LC0LG_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F E [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2755_21 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_1LC0LG_1RB0RE_1LD0LF_0RF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G E [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2755_22 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_1LC1LG_1RB0RE_1LD0LF_0RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G E [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2755_23 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LG0LD_1LA---_0RA0RE_1LA0LB_1LF0RF") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2755_24 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LG0LD_1LA---_0RA0RE_1LA0LB_1RF0RF") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
