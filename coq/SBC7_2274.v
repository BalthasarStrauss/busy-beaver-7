(* SBC7_2274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_2274_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LG1LD_1LA---_1LD1RF_0LF0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RG1RD_1RA---_1RD1LF_0RF0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_2274_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LG1LD_1LA---_1LD1RF_0LF0RA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RG1RD_1RA---_1RD1LF_0RF0LA_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_2274_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LG1LD_1LA---_1LG1RF_0LF0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RG1RD_1RA---_1RG1LF_0RF0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_2274_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LG1LD_1LA---_1LG1RF_0LF0RA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RG1RD_1RA---_1RG1LF_0RF0LA_1RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_2274_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LG1LD_1LA0RF_1LD1RE_---1RB_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RG1RD_1RA0LF_1RD1LE_---1LB_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2274_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LF_0RA1RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RF_0LA1LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2274_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LF_0RA1RA_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RF_0LA1LA_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2274_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LF_0RA1RA_1RG0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RF_0LA1LA_1LG0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2274_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LF_0RA1RC_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RF_0LA1LC_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2274_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LF_0RA1RC_1RB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RF_0LA1LC_1LB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2274_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LF_0RA1RC_1RG0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RF_0LA1LC_1LG0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2274_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LF_0RA1RF_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RF_0LA1LF_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2274_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LG_0RA1RF_1RB---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RG_0LA1LF_1LB---_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2274_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB0LG_0RA1RF_1RB---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB0RG_0LA1LF_1LB---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2274_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB0LD_1LB1LG_0LF1LE_1RA0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB0RD_1RB1RG_0RF1RE_1LA0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
