(* BEC7_2960.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2960) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2960_00 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RG1LD_1LE0RC_0RF1LF_1LA0LF_1RB---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2960_01 : ~halts (TM_from_str "1RB1RD_0LC0RC_---1LD_0RD0RE_1RA0LF_1LG0LF_1LE0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G D [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2960_02 : ~halts (TM_from_str "1RB1RD_0LC0RC_1RD1LB_0LE1RF_1LC0LE_0RG---_0RG0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E G [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2960_03 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LD1LC_1RA0LF_0LD0RE_---1LG_1LD0RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2960_07 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RF0LD_1LE0RG_1LB0RD_1RA0RF_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D A [0] [1] [0;0;1;1] [0;0;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2960_09 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RD0LD_1RE1LF_1RA0RE_0LG0LA_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2960_13 : ~halts (TM_from_str "1RB1RD_0LC1RA_0LB0RD_1LE0RG_1LF---_1RA0LC_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LA_0RB0LD_1RE0LG_1RF---_1LA0RC_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2960_14 : ~halts (TM_from_str "1RB1RD_0LC1RA_0LB0RD_1LE0RG_1LF---_1RA1LF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LA_0RB0LD_1RE0LG_1RF---_1LA1RF_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2960_15 : ~halts (TM_from_str "1RB1RD_0LC1RA_0LB0RD_1LE0RG_1RF---_1RA1LF_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LA_0RB0LD_1RE0LG_1LF---_1LA1RF_1RC1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2960_18 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RG0LD_0RE0LC_1LF0RA_1LD0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LG_1LG0RD_0LE0RC_1RF0LA_1RD0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2960_19 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RF_1LE0RG_0LE1LF_0LA0RA_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0LF_1RE0LG_0RE1RF_0RA0LA_0RB1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2960_20 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RG_1LE1RE_0LF1LG_0LE0RC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD0LG_1RE1LE_0RF1RG_0RE0LC_0RA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2960_21 : ~halts (TM_from_str "1RB1RD_0RC---_0RD1RC_1LE0RG_0LE1LF_0LA0RA_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0LD1LC_1RE0LG_0RE1RF_0RA0LA_0RB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=111 *)
Lemma bec7_2960_22 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RF_1LE1LE_1RC0LC_0LE1RG_0RG0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C G [0] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [0;0;0] [1;1;1] [0] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2960_24 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RA_1LE0RG_1LB1RF_1RE0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RB_1RD1LA_1RE0LG_1RB1LF_1LE0RD_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
