(* SBC7_7242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7242_00 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7242_01 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7242_02 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE1LB_1LE0RA_1LD0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE1RB_1RE0LA_1RD0RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7242_03 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE1LB_1LE0RA_1LD0LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE1RB_1RE0LA_1RD0RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7242_04 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7242_05 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_7242_06 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LG1RD_1LE1RB_0LF0RE_1LA---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RG1LD_1RE1LB_0RF0LE_1RA---_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_07 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_0RF0LA_1RC---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_0LF0RA_1LC---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_08 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_0RF0LA_1RC---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_0LF0RA_1LC---_0RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_09 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_0RF0LA_1RC---_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_0LF0RA_1LC---_0LG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_10 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_0RF0LA_1RC---_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_0LF0RA_1LC---_1LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_11 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_0RF0LA_1RC---_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_0LF0RA_1LC---_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_12 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LB_0RF0LA_1RC---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RB_0LF0RA_1LC---_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_13 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LF_0RF0LA_1RC---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RF_0LF0RA_1LC---_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7242_14 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LA0RD_1RE0LG_0RF0LA_1RC---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_1RA0LD_1LE0RG_0LF0RA_1LC---_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
