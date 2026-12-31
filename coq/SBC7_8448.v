(* SBC7_8448.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8448) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_00 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_1RG---_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_1LG---_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_01 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RF_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LF_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_02 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LF0RC_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RF0LC_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_03 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LF0RC_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RF0LC_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8448_04 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LF0RC_0LA1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RF0LC_0RA1LG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_05 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LF_1LC0RC_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RF_1RC0LC_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_06 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LB_1LC0RC_0RF0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RB_1RC0LC_0LF0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_07 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LB_1LC0RC_1RA0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RB_1RC0LC_1LA0RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_08 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE1LF_1LC0RC_0LG0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE1RF_1RC0LC_0RG0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_8448_09 : ~halts (TM_from_str "1RB1LE_0LC0LF_1LC1RD_0RE0RC_1LF0RC_0LA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_1RC1LD_0LE0LC_1RF0LC_0RA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8448_10 : ~halts (TM_from_str "1RB1LE_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8448_11 : ~halts (TM_from_str "1RB1LE_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8448_12 : ~halts (TM_from_str "1RB1LE_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8448_13 : ~halts (TM_from_str "1RB1LE_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8448_14 : ~halts (TM_from_str "1RB1LE_0LC0LF_1RD1RD_0RE0LB_1LF0RF_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_1LD1LD_0LE0RB_1RF0LF_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
