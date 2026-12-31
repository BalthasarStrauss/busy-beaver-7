(* BEC7_2696.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2696) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2696_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RA1LB_1LA0LE_0LD---_1LD0RG_1RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2696_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RF1RA_---0LE_1LB0LD_0LC0RG_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1LF1LA_---0RE_1RB0RD_0RC0LG_1LB1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2696_07 : ~halts (TM_from_str "1RB1LD_1LC0RG_---0RA_1LE0LA_0RF0LD_1LF1LA_0RB1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2696_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LA0LD_0LE1RB_1RF1LA_1RC0RF_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2696_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LG1RA_---0LE_1LF1LB_0RC0LD_0LE0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2696_10 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE1RA_0LB0LD_0LA0RF_0RA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE1LA_0RB0RD_0RA0LF_0LA0RF_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [1;0;0;0] [1;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2696_11 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE1RA_0LB0LD_0LA0RF_0RA0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE1LA_0RB0RD_0RA0LF_0LA0LE_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [1;0;0;0] [1;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2696_12 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE1RA_0LB0LD_0LA0RF_0RA1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE1LA_0RB0RD_0RA0LF_0LA1LB_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [1;0;0;0] [1;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2696_13 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE1RA_0LB0LD_0LA0RF_0RA1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE1LA_0RB0RD_0RA0LF_0LA1LC_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [1;0;0;0] [1;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=101000 *)
Lemma bec7_2696_14 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF1LD_1LE---_1LC1LF_0LE0RA_1RE0RB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0;0;0;0] [1;0;1;0;0;0] [1;1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2696_15 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RF0RD_1LB0LE_0LF---_1LB1RG_1LB0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=1010 *)
Lemma bec7_2696_18 : ~halts (TM_from_str "1RB1LD_1LC1LD_1RE0LD_1LA1LC_---0RF_1RG0RD_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RD_1LE0RD_1RA1RC_---0LF_1LG0LD_1LA1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G D [1] [0] [1;1;1;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [1;0;1;0] [0;1;1;1] [1;0;1] [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0011 *)
Lemma bec7_2696_21 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RD0LC_1LA1RF_1LB0RE_---1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1LD0RC_1RA1LF_1RB0LE_---1LG_1LC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G C [1] [0] [0;0;0;0] [0;0;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2696_22 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RF1RA_0LB1LE_1LD0RG_---1RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RE_1LF1LA_0RB1RE_1RD0LG_---1LG_0LF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G E [1] [1] [1;1] [0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [0;1] [1] [1] [1] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2696_23 : ~halts (TM_from_str "1RB1LD_1LC1RA_0LD0LC_0RE0RA_1RF1RA_1RG---_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_0RD0RC_0LE0LA_1LF1LA_1LG---_0LE1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2696_24 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RD0LC_0LB1RE_0RF0RA_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LA_0LD0RC_0RB1LE_0LF0LA_1LD0LG_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
