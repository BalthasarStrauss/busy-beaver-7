(* SBC7_6465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6465_00 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1LF_0LB1RG_1RC---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1RF_0RB1LG_1LC---_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6465_01 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1LF_0LB1RG_1RC---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1RF_0RB1LG_1LC---_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6465_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1LF_0LB1RG_1RC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1RF_0RB1LG_1LC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6465_03 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1RC_0LB1RG_0RE0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1LC_0RB1LG_0LE0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6465_04 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1RC_0LB1RG_1LC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1LC_0RB1LG_1RC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6465_05 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD0LA_1LE1RC_0LB1RG_1RC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD0RA_1RE1LC_0RB1LG_1LC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6465_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_0LE1LB_0RF0LG_1LG1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_0RE1RB_0LF0RG_1RG1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6465_07 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_0LE1LE_0RF0LG_1LG1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_0RE1RE_0LF0RG_1RG1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6465_08 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_0LE1RC_0RF0LG_1LG1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_0RE1LC_0LF0RG_1RG1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6465_09 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE0RE_0LB1RC_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE0LE_0RB1LC_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6465_10 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE0RE_0LB1RC_0LG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE0LE_0RB1LC_0RG0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6465_11 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE1LB_0LB0RG_0LE1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE1RB_0RB0LG_0RE1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6465_12 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE1RC_0LB0RG_0LE1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE1LC_0RB0LG_0RE1RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6465_13 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE1RC_0LB0RG_0LE1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE1LC_0RB0LG_0RE1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6465_14 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE1RC_0LB1RF_---0LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE1LC_0RB1LF_---0RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
