(* SBC7_5817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_00 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA0RD_0LF---_1RE1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA0LD_0RF---_1LE1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_01 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG0RE_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG0LE_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_02 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG0RE_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG0LE_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_03 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG0RE_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG0LE_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_04 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG0RE_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG0LE_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_05 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_06 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_08 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_09 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_10 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_11 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_12 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1RD_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1LD_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_13 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1RD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1LD_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5817_14 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1LB_0LF---_1LG1RD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1RB_0RF---_1RG1LD_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
