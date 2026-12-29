(* SBC7_4542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4542_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1LD_1LA1LE_1LA---_0RA0LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RC1RD_1RA1RE_1RA---_0LA0RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4542_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1LD_1LA1LE_1LA---_0RA1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RC1RD_1RA1RE_1RA---_0LA1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4542_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1LD_1RC1LE_1LA0RF_---1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RC1RD_1LC1RE_1RA0LF_---1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4542_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1LE_1LA1LC_0RA0LF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LB1RE_1RA1RC_0LA0RF_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4542_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1LE_1LA1LC_0RA0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LB1RE_1RA1RC_0LA0RF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4542_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1LE_1LA1LC_0RA1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LB1RE_1RA1RC_0LA1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4542_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1LE_1LA1LC_0RA1RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LB1RE_1RA1RC_0LA1LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4542_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1LE_1LA1LE_0RA1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LB1RE_1RA1RE_0LA1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4542_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1LE_1RB0RD_1RE0LG_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4542_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1RE_1LA1LE_0RA1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LB1LE_1RA1RE_0LA1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_4542_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RD1LE_1LA1LC_0RA0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LD1RE_1RA1RC_0LA0RF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_4542_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RD1LE_1LA1LC_0RA1RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LD1RE_1RA1RC_0LA1LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4542_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RF1RE_1LA1LE_0RA0LF_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LF1LE_1RA1RE_0LA0RF_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4542_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RF1RE_1LA1LE_0RA1RB_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LF1LE_1RA1RE_0LA1LB_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_4542_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1LA1LE_1LA1LC_0RA0LF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1RA1RE_1RA1RC_0LA0RF_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.
