(* SBC7_5033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5033_00 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RF_1RA1LE_1RG0LC_0RE0RA_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_5033_01 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_1LE0LD_0LF1LG_0LG---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_5033_02 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_1LE0LD_1LF1LG_1RG---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5033_03 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_1RF1LE_1RD0LC_---0RB_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_5033_04 : ~halts (TM_from_str "1RB0RB_1RC0RA_1RD1RB_0RE0LD_0LF0LD_1LG---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5033_05 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD1RF_1RA1LE_0LC0LC_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5033_06 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD1RF_1RB1LE_0LC0LC_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5033_07 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD1RF_1RB1LE_1RD0LC_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5033_08 : ~halts (TM_from_str "1RB0RB_1RC0RC_0RD1LA_1LE1RF_0LF---_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5033_09 : ~halts (TM_from_str "1RB0RB_1RC0RD_0LB---_1RE1RA_1RF0LG_0LE1RD_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5033_10 : ~halts (TM_from_str "1RB0RB_1RC0RD_0LB0LE_1LE0LC_1LF---_1RG0LC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5033_11 : ~halts (TM_from_str "1RB0RB_1RC0RD_0LD---_1LF0RE_0LD1RA_1RE1LG_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5033_12 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_0LF0LF_1LB0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5033_13 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD0RA_0RC1LE_1RD0LF_1LB0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5033_14 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD1RG_0LE0LD_1LF1LG_0LA---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD1LG_0RE0RD_1RF1RG_0RA---_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
