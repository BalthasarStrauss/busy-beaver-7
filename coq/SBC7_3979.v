(* SBC7_3979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3979_00 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_0LE0RA_1LG0LG_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_0RE0LA_1RG0RG_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3979_01 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_0LE0RA_1LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_0RE0LA_1RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_3979_02 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_0LE0RA_1LG1RE_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_0RE0LA_1RG1LE_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_3979_03 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_0LF0RA_1LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_0RF0LA_1RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_3979_04 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA---_0LF1RE_1LG0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA---_0RF1LE_1RG0LA_0LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3979_05 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LC0LF_1RD1RA_0RG1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3979_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1RA0LA_1RD0RA_0LG0LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3979_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RA1LE_0RA0LB_0LG1RE_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3979_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RA1LE_0RA0LB_0LG1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3979_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RA1LE_1LF0LB_0RC1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3979_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RE1RA_0LF0RG_1LA1LF_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3979_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RE1RA_1LD0RG_1LA1LF_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3979_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RE1RA_1LF0RG_1LA1LF_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3979_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RE1RF_1RA0RG_1LA1RF_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3979_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0RB_1RE1LC_1LA0RG_1LA0LE_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
