(* SBC7_5315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5315_00 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE0RC_1LC1LE_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE0LC_1RC1RE_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5315_01 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE0RC_1LC1LE_0LB0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE0LC_1RC1RE_0RB0LA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5315_02 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_0LC0LE_1LG0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_0RC0RE_1RG0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5315_03 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_0RD0LE_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_0LD0RE_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5315_04 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_0RD1LB_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_0LD1RB_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5315_05 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_0RD1LE_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_0LD1RE_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_5315_06 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LB_0RE1LB_0LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RB_0LE1RB_0RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5315_07 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LF_0LC0LB_0RA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RF_0RC0RB_0LA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5315_08 : ~halts (TM_from_str "1RB0RC_1LC1LG_1RF0LD_1LE1LF_0LC0LE_0RA0LG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_1LF0RD_1RE1RF_0RC0RE_0LA0RG_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5315_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LE0LD_1LC1LF_0RA---_0RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0RE0RD_1RC1RF_0LA---_0LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_5315_10 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LE0LD_1LC1LG_1LF0RF_1RE1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0RE0RD_1RC1RG_1RF0LF_1LE1LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5315_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5315_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_5315_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LF0LD_0LE1LG_0RF0RE_1RA---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0RF0RD_0RE1RG_0LF0LE_1LA---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5315_14 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LC1LF_---1LA_0RA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RC1RF_---1RA_0LA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.
