(* SBC7_5819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_00 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1LG1RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1RG1LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_01 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_02 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_03 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF---_1RE1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF---_1LE1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5819_04 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF0LD_1LG---_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF0RD_1RG---_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5819_05 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF0LD_1LG---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF0RD_1RG---_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_06 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF0LG_1LC---_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF0RG_1RC---_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF0LG_1LC0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF0RG_1RC0LG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_08 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF0LG_1LC1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF0RG_1RC1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_09 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF1LG_1LC1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF1RG_1RC1RC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5819_10 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF1LG_1LC1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF1RG_1RC1LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_11 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RB_0LF1LG_1LC1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LB_0RF1RG_1RC1LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_12 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RG_0LF---_1LC1LC_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LG_0RF---_1RC1RC_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5819_13 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RD_0LA1RG_0LF---_1LC1RD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LD_0RA1LG_0RF---_1RC1LD_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5819_14 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD1LA_0LA---_0LF0RA_1LG0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD1RA_0RA---_0RF0LA_1RG0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
