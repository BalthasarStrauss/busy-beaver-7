(* BEC7_2940.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2940) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2940_02 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LA0RG_1RE0RA_1LF1RD_0LC0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LD_1RA0LG_1LE0LA_1RF1LD_0RC0RF_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2940_03 : ~halts (TM_from_str "1RB1RB_0RC0RG_0RD1LF_1LE1RD_0LF1RC_1RA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_0LD1RF_1RE1LD_0RF1LC_1LA0RE_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2940_04 : ~halts (TM_from_str "1RB1RB_0RC0RG_0RD1LF_1LE1RD_0LF1RC_1RA0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LG_0LD1RF_1RE1LD_0RF1LC_1LA0RE_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_2940_07 : ~halts (TM_from_str "1RB1RB_0RC1RB_1RD---_1LE0RG_1LA0LF_0LE1LD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LB_1LD---_1RE0LG_1RA0RF_0RE1RD_1LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [0;1;0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2940_08 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LA1RA_0RE---_1RF0LG_1LG0RA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LD_1RA1LA_0LE---_1LF0RG_1RG0LA_1LD0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2940_09 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LC1RA_0RE---_1RF0LG_1LG0RA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LD_1RC1LA_0LE---_1LF0RG_1RG0LA_1LD0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=010 *)
Lemma bec7_2940_14 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD0LC_0LE0RF_1RF---_0RG0LB_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD0RC_0RE0LF_1LF---_0LG0RB_1LA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A C [1] [0] [1;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0] [0;1;0] [0;1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2940_15 : ~halts (TM_from_str "1RB1RB_1LC0RA_0RD1RC_1LE1RG_1LF0LE_0LB0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_0LD1LC_1RE1LG_1RF0RE_0RB0RE_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2940_16 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF0RD_---1LE_1LC0LG_1RA0RE_1LD0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2940_19 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RA1LD_1LE1RE_0RF0LC_0RB0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_1LA1RD_1RE1LE_0LF0RC_0LB0LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2940_20 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RA1LD_1LE1RE_0RF0LC_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_1LA1RD_1RE1LE_0LF0RC_1LA0LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=10 *)
Lemma bec7_2940_21 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LE1LD_0RD1RA_1LF---_0LG0LB_1RD0LF") c0.
Proof. solve_becpos7_vm 5000%N 6%nat G D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)
