(* SBC7_2553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LB0RD_1LE0RG_0LF0RB_1LA---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LC0RD_1LE0RF_0LF0RB_1LA---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LC0RD_1LE0RG_0LF0RB_1LA---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1LE0RG_0LF0RB_1LA---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2553_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2553_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2553_06 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2553_07 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_08 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LG0RD_1LE0RG_0LF0RB_1LA---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_09 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LG0RD_1LE0RG_0LF0RB_1LA---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_10 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RA0RD_1LE0RC_0LF0RB_1LA---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_11 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RA0RD_1LE0RC_0LF0RB_1LA---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_12 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RA0RD_1LE0RC_0LF0RB_1LA---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_13 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RA0RD_1LE0RC_0LF0RB_1LA---_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2553_14 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RA0RD_1LE0RG_0LF0RB_1LA---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
