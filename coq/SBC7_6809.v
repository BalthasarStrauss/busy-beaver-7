(* SBC7_6809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6809_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0RD_---0LE_1RC0RA_1RG1LC_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LF0RD_0RB1LE_0LF0RA_1RD0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LE_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RE_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6809_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB0LD_0LE0LD_1RC1LD_0RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB0LD_0LE0LD_1RC1LD_0RA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6809_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB0LD_0LE0LD_1RC1LD_0RA0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6809_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB1RD_1RC1LE_0LD0LE_0RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB1RD_1RC1LE_0LD0LE_0RA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6809_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RB1RD_1RC1LE_0LD0LE_1LB0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD0LB_0RB1LE_0LF0RA_1RD0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD0LC_0LB0LE_0RF---_1LA1RE_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD0RC_0RB1LE_0LF0RA_1RD0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD1LB_0RB1LE_0LF0RA_1RD0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD1LC_0RB1LE_0LF0RA_1RD0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6809_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD1LC_0RB1LE_0LF0RA_1RD0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
