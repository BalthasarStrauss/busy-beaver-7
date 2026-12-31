(* SBC7_9384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_0LF---_1LG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_0RF---_1RG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_0LF---_1RC0LD_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_0RF---_1LC0RD_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9384_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_0LF---_1RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_0RF---_1LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_0LF0RC_1LA0LD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_0RF0LC_1RA0RD_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_0LF0RD_1LC0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_0RF0LD_1RC0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_0LF0RG_1LA0LD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_0RF0LG_1RA0RD_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RB_1RA0LF_1LC0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LB_1LA0RF_1RC0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RD_0LF---_1LC0LD_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LD_0RF---_1RC0RD_0LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RD_0LF0LB_0RC0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LD_0RF0RB_0LC0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RD_0LF1LB_0RC0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LD_0RF1RB_0LC0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RE_0LF0LB_1RC0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LE_0RF0RB_1LC0RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RG_0LF---_1LC0LD_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LG_0RF---_1RC0RD_0LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RG_0LF---_1LC0LD_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LG_0RF---_1RC0RD_0LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RG_0LF---_1LC0LD_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LG_0RF---_1RC0RD_0LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9384_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD1RB_0LA0RG_0LF---_1LC0LD_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD1LB_0RA0LG_0RF---_1RC0RD_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
