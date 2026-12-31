(* SBC7_10373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10373_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC0RF_0RF---_1RC1RB_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC0LF_0LF---_1LC1LB_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10373_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC0RF_0RF---_1RC1RB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC0LF_0LF---_1LC1LB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10373_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC0RF_0RF---_1RC1RB_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC0LF_0LF---_1LC1LB_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10373_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_0LC1RA_0RF---_1RC1RB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_0RC1LA_0LF---_1LC1LB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10373_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1LE_0LA1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1RE_0RA1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10373_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1LE_0LA1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1RE_0RA1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10373_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1LE_1LB1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1RE_1RB1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10373_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1LE_1LB1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1RE_1RB1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10373_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_0LA1LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_0RA1RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10373_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_0LA1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_0RA1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10373_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_0LA1LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_0RA1RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10373_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_0LA1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_0RA1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10373_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_0LA1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_0RA1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10373_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_0LA1RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_0RA1LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10373_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_1LB1LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_1RB1RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
