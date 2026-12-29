(* SBC7_6633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_00 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1RA_1RB1LD_0RF0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_01 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1RF_1RB1LD_---1LC_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6633_02 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RD_0LE0LE_1RA0LC_1RE0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6633_03 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE---_1RB0LB_0LE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6633_04 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE---_1RB0LB_0RG0RA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6633_05 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE0LB_1RB0LB_0RD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_06 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE0RB_1RB0LB_0RA0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_07 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE0RB_1RB1LD_1RA0RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_08 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE1RA_1RB1LD_---0RG_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_09 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE1RA_1RB1LD_---1LC_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE1RA_1RB1LD_---1LD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6633_11 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE1RA_1RB1LD_0RC0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6633_12 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RE_0LE1RA_1RB1LD_0RF0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6633_13 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD0LE_0LC0RF_1LC1LE_1RA0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6633_14 : ~halts (TM_from_str "1RB0RG_0RC1LG_1LD0RA_0LE1LG_0RA0LF_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_1RD0LA_0RE1RG_0LA0RF_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
