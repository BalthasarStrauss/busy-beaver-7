(* SBC7_10374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10374_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_1LB1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_1RB1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10374_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_1LB1LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_1RB1RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10374_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_1LB1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_1RB1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10374_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_1LB1RB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_1RB1LB_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10374_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_0RF1RB_1LB1RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_0LF1LB_1RB1LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10374_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_0LE1LB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_0RE1RB_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10374_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_0LE1LB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_0RE1RB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10374_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_0LE1LB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_0RE1RB_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10374_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_0LE1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_0RE1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10374_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_1LA1LB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_1RA1RB_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10374_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_1LA1LB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_1RA1RB_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10374_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_1LA1LB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_1RA1RB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10374_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_1LA1LB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_1RA1RB_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10374_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_1LA1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_1RA1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10374_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA1LD_1LA---_1RF1RB_1LC1LB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA1RD_1RA---_1LF1LB_1RC1RB_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
