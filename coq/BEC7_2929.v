(* BEC7_2929.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2929) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2929_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LA_0RB1RF_0RG0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RA_0LB1LF_0LG0LE_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2929_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LA_0RF---_1RG0RC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RA_0LF---_1LG0LC_0RA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2929_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1LE1LB_1RA0LF_---0LD_1RE0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [1] [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2929_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA1LD_1LB0LE_1LF1LC_---0LG_0LF0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [1] [0;1;1] [1;1;1] [1;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [1;1;1] [0;1;1] [1;1;1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2929_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA1LD_1LE0LF_1LC---_0LD0LG_1RB0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
