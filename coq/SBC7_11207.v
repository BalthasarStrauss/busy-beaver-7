(* SBC7_11207.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11207) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11207_00 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1LE_0LA0LC_1LB0RF_0RA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11207_01 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1LE_0LA0LC_1LB0RF_1LB0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11207_02 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1LG_0LA0LE_1LD1LF_1LB0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11207_03 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RE_1RG0LC_0RF---_0RG1LC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11207_04 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RD0LG_0RE0RG_1RF---_1LC0LA_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LD0RG_0LE0LG_1LF---_1RC0RA_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11207_05 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RE_0LE0RF_1RF0LA_0RC1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11207_06 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11207_07 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11207_08 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11207_09 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11207_10 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_11207_11 : ~halts (TM_from_str "1RB1RD_0LB0RC_1RD0LE_1LE0RA_0LG0LF_0RE---_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0LC_1LD0RE_1RE0LA_0RG0RF_0LE---_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_11207_12 : ~halts (TM_from_str "1RB1RD_0LB0RC_1RD0LE_1LE0RA_0LG0LF_1LC---_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0LC_1LD0RE_1RE0LA_0RG0RF_1RC---_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11207_13 : ~halts (TM_from_str "1RB1RD_0LB1RC_0LD0LB_1RF1LE_0LC1RC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11207_14 : ~halts (TM_from_str "1RB1RD_0LB1RC_0LD0LB_1RF1LE_0LC1RE_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
