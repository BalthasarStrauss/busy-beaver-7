(* SBC7_11619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RD1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LD1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_01 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RD1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LD1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_02 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RD1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LD1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_03 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_04 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_05 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_06 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_07 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LD_---1LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RD_---1RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_08 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LD_---1LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RD_---1RG_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_09 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LE_0LG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RE_0RG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_10 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LE_1LG1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RE_1RG1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_11 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LE_1LG1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RE_1RG1RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_12 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LE_1LG1LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RE_1RG1RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_13 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LG_---1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RG_---1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11619_14 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RD_0LA1RB_0LF0LG_0LD1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LD_0RA1LB_0RF0RG_0RD1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
