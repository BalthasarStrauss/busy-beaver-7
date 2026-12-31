(* SBC7_10098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RA0LE_1LD0LE_0RD1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RA0LE_1LD0LE_0RE1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RA0LE_1LD0LE_1RD1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RA0LE_1LD0LE_1RE1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10098_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RB0RE_0LA1LE_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_10098_05 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RC0LE_1LG1LF_0RG---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10098_06 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RE0LD_0LF0RA_1RD1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10098_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD0LC_0RD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD0LE_0RD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD0LE_0RE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10098_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD0LE_0RE0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD0LE_1RD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10098_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD0LE_1RE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10098_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RB_0LA0RE_1LB1RD_1RA0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10098_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1LB_1LF0LE_1LB0LC_1RF0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1RB_1RF0RE_1RB0RC_1LF0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.
