(* SBC7_561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_561_00 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1RE0RF_1LC1LB_1RB1RF_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_561_01 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LF_0LE0RA_1RC1LB_1LC1LE_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_561_02 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LG_0LE0RA_1LF0LE_1RD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RG_0RE0LA_1RF0RE_1LD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_561_03 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RE_1LC0RA_1RC0LF_0LG0LG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 8%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_561_04 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RE_1LC0RA_1RC0LF_0LG1RD_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 8%nat G E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_561_05 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1RE0RF_0LF0LG_1LA1LG_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_561_06 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1RE1RA_0LF0LG_1LA1LG_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_561_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_561_08 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0LE_1RA1LF_0LD0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_561_09 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0LE_1RA1LF_0LD0LB_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_561_10 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0LG_1RA1LF_0LD0LB_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_561_11 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0LG_1RA1LF_0LD0LB_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010110 d1a=- *)
Lemma sbc7_561_12 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RE_0LE0RF_1LB1LF_0LD0LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_561_13 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RF_1LE1LE_0LF1LB_1RA0LD_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_561_14 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RF_1LE1LE_0LG1LC_1RA0RB_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
