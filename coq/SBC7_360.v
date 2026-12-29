(* SBC7_360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_360_00 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RA_1RE0LC_1LB1RG_0LG0LB_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_360_01 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RA_1RE1RB_1LB1RG_0LG0LB_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_360_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0RE1LG_1LF0LB_1LC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0LE1RG_1RF0RB_1RC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_360_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0RE1LG_1LF1RD_1LC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0LE1RG_1RF1LD_1RC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_360_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0RE1RF_1LF0LB_1LC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0LE1LF_1RF0RB_1RC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_360_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RB_0RE1RF_1LF1RD_1LC1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LB_0LE1LF_1RF1LD_1RC1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_360_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RC_0RE0RE_1RF1RB_1LE1LG_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_360_07 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RC_1LE0RB_0LG0LF_1LE0LA_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_360_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_0LE0LE_0RA1LF_0LG0RG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_360_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_0LE0LE_1RA1LF_0LD0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_360_10 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_0LE0LE_1RA1LF_0LD0RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_360_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_0LE0RF_1RA1LF_0LD0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_360_12 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_0LE0RF_1RA1LF_0LD0RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_360_13 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_1LC0LE_0RA1LF_0LG0RG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_360_14 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RE_1LE0LG_1LB0RC_1LC0LB_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LE_1RE0RG_1RB0LC_1RC0RB_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
