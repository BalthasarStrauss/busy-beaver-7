(* SBC7_3558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF---_1LB1RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF---_1RB1LG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3558_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF---_1LB1RG_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF---_1RB1LG_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_3558_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF---_1LG0LF_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF---_1RG0RF_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF---_1LG1RC_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF---_1RG1LC_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF---_1LG1RC_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF---_1RG1LC_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF---_1LG1RC_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF---_1RG1LC_1RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF0LG_0RE1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF0RG_0LE1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF0LG_1LB0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF0RG_1RB0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3558_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF0LG_1LB1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF0RG_1RB1LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF0LG_1LB1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF0RG_1RB1LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF1LG_0RE1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF1RG_0LE1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF1LG_0RE1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF1RG_0LE1LC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF1LG_1LA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF1RG_1RA1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF1LG_1LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF1RG_1RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3558_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RB0RD_1LF1LG_1RE1RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1LB0LD_1RF1RG_1LE1LC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
