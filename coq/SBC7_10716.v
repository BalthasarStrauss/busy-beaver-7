(* SBC7_10716.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10716) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10716_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_---0LE_1LB0LF_1LE1LG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_---0RE_1RB0RF_1RE1RG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10716_01 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_0LD0LE_1LB0LF_1LE0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_0RD0RE_1RB0RF_1RE0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10716_02 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_0LG0LE_1LB0LF_1LE1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_0RG0RE_1RB0RF_1RE1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10716_03 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_1LG0LE_1LB0LF_1LE0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_1RG0RE_1RB0RF_1RE0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10716_04 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LA_1LG1LE_0LF1RF_---0LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RA_1RG1RE_0RF1LF_---0RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10716_05 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LE_1LE1LD_0LA0LF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RE_1RE1RD_0RA0RF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10716_06 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LE_1LE1LD_1RB0LF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RE_1RE1RD_1LB0RF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10716_07 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LG_---0LE_1LB0LF_1LE1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RG_---0RE_1RB0RF_1RE1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_10716_08 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LG_0LE1LE_1LF0LC_1RB0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RG_0RE1RE_1RF0RC_1LB0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_10716_09 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LG_0LE1LE_1LF0LC_1RB0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RG_0RE1RE_1RF0RC_1LB0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10716_10 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LG_0LE1LE_1LF1LC_1RB0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RG_0RE1RE_1RF1RC_1LB0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10716_11 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1LG_0LE1LE_1LF1LC_1RB0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1RG_0RE1RE_1RF1RC_1LB0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10716_12 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10716_13 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10716_14 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1LG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
