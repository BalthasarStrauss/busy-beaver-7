(* SBC7_2363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1LF_1RF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1RF_1LF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_0LG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_0RG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_0RD0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_0LD0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_0RD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_0LD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_0RE1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_0LE1RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2363_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_0RE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_0LE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2363_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_0RG0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_0LG0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_1LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_1RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_1LA1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_1RA1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2363_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LB1RB_1LG1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RB1LB_1RG1RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_2363_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LE1LF_1RF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RE1RF_1LF0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2363_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LE1RB_0LG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RE1LB_0RG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2363_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LE1RB_0RD0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RE1LB_0LD0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2363_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LE1RB_0RD1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RE1LB_0LD1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2363_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1LA1LD_0LE1RB_0RE0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RF_1RA1RD_0RE1LB_0LE0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
