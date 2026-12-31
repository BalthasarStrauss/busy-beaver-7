(* BEC7_2583.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2583) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=011 *)
Lemma bec7_2583_02 : ~halts (TM_from_str "1RB0RF_0LC1RG_0LD1LD_0RE0LB_1LF1RA_1RD0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_0RD1RD_0LE0RB_1RF1LA_1LD0LF_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [0;1;0] [0;1;1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2583_03 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LD1LC_1RE0LB_---1RA_1LA0RF_0LC0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2583_04 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0LA_0RE0RB_1RF1RA_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD0RA_0LE0LB_1LF1LA_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2583_05 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0RB_1RE1LD_1RF1RA_1RC0LG_1LF0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2583_06 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LE_1LE1RE_1LF1RG_1RC0LF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RE_1RE1LE_1RF1LG_1LC0RF_1LC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2583_07 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RG_0RE1RD_1LF1RA_1LG0LA_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0LD0LG_0LE1LD_1RF1LA_1RG0RA_1LD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2583_08 : ~halts (TM_from_str "1RB0RF_0RC---_1LC1LD_0LE0LC_1LF0RG_1RA0RG_0RA0LD") c0.
Proof. solve_becpos7_vm 5000%N 7%nat D F [1] [0] [0;0;0] [1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2583_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_1LE0LG_1RA0LD_0RA0LC_0LD0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2583_12 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LE_1LE0LG_1RA0LD_0RA0LC_0LD1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2583_13 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LA_1LE1RF_1LC0LE_0LG1RA_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RA_1RE1LF_1RC0RE_0RG1LA_0LD1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2583_15 : ~halts (TM_from_str "1RB0RF_0RC0LB_0RD---_1LE1RA_0LF0LA_1RG1LE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_0LD---_1RE1LA_0RF0RA_1LG1RE_1RB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2583_16 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RD_1LE1RA_1LB0LA_0LD0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LD_1RE1LA_1RB0RA_0RD0LG_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2583_17 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RD_1LE1RA_1LB0LA_0LD0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LD_1RE1LA_1RB0RA_0RD0LG_---1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [1] [0] [1;1;1;0] [0;1;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1] [0] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2583_18 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RD_1LE1RA_1LB0LA_0LD0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LD_1RE1LA_1RB0RA_0RD0LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2583_20 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RD_1LE1RA_1LB0LA_0LD1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LD_1RE1LA_1RB0RA_0RD1LG_---1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [1] [0] [1;1;1;0] [0;1;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1] [0] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2583_22 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB---_0RG1LF_1RB1RC_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB---_0LG1RF_1LB1LC_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2583_23 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB---_0RG1LF_1RB1RC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB---_0LG1RF_1LB1LC_1RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2583_24 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB0LA_0LF0RD_---1RG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB0RA_0RF0LD_---1LG_1LA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
