(* SBC7_9357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9357_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD0RB_1LE1RA_0LF1RG_0LA1RA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9357_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_0RD1LD_1LE1RA_0LF0RB_0LA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9357_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LC1RD_0RF0LA_0LA0LB_0RA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9357_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LC1RD_0RF0LA_0LA0RD_0RA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9357_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LC1RD_0RF0LA_0LA0RD_0RA0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9357_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LC1RD_0RF0LA_0LA1LC_0RA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9357_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LC1RD_0RF0LA_0LA1LE_0RA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9357_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LC1RD_0RF0LA_0LA1LF_0RA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9357_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB0LF_0RA0LD_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB0RF_0LA0RD_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9357_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB0RC_0RA0LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB0LC_0LA0RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9357_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB0RC_0RA0LD_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB0LC_0LA0RD_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9357_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB1LD_0RA0LA_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB1RD_0LA0RA_1LC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9357_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB1LD_0RA0LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB1RD_0LA0RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9357_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB1LD_0RA0LD_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB1RD_0LA0RD_0LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_9357_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0LF_0LA---_0LB1RB_0RA0LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0RF_0RA---_0RB1LB_0LA0RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.
