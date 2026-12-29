(* SBC7_7130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7130_00 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LD0LD_0LE0LF_1LF0RF_0RA0LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0RD0RD_0RE0RF_1RF0LF_0LA0RB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7130_01 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LD0LD_0LE0RB_1LF0RF_0RA0LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0RD0RD_0RE0LB_1RF0LF_0LA0RB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7130_02 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LD0LD_0LE1RB_1LF0RF_0RA0LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0RD0RD_0RE1LB_1RF0LF_0LA0RB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7130_03 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RE0RD_0RC1RC_0RF0LF_1LB---_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7130_04 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RE0RD_0RC1RC_0RF0LF_1LB---_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7130_05 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RE1RD_1LA0RC_1LB1LF_0LA0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0LE1LD_1RA0LC_1RB1RF_0RA0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7130_06 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RE1RD_1RA0RC_1LB1LF_0LA0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0LE1LD_1LA0LC_1RB1RF_0RA0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7130_07 : ~halts (TM_from_str "1RB1LA_1LC1LG_1RC0LD_0LE1RB_1LF0RF_0RA0LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_1LC0RD_0RE1LB_1RF0LF_0LA0RB_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7130_08 : ~halts (TM_from_str "1RB1LA_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7130_09 : ~halts (TM_from_str "1RB1LA_1LC1RB_1RD0LD_0LB0RE_1RF---_0LA0RG_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7130_10 : ~halts (TM_from_str "1RB1LA_1LC1RC_0LD0RB_0RG0LE_1RF1LA_1RD---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7130_11 : ~halts (TM_from_str "1RB1LA_1LC1RC_0LF0RD_---1RE_1LF0RA_1LG0LE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LC_0RF0LD_---1LE_1RF0LA_1RG0RE_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7130_12 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RD0RB_0LE0RG_1LF---_0LD1LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7130_13 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RD0RB_0LE0RG_1LF---_0LD1RA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7130_14 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RD0RB_0RE0RG_1RF0LF_1LE0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
