(* SBC7_5333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_5333_00 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RE_1LG0LE_0RF1LB_0LD1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LE_1RG0RE_0LF1RB_0RD1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5333_01 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RG_1LF0RE_1RG0LD_1RC0LF_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5333_02 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RE_1LF0LE_0RG0RF_1RA0LC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LE_1RF0RE_0LG0LF_1LA0RC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5333_03 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RF_0LE1LD_1RB0LD_1RG0RA_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5333_04 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RF_0LE1LD_1RB0LD_1RG0RA_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5333_05 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_1LF0RE_0RC0LC_1RA0RE_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5333_06 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RC_1LE1RG_1RA1LF_1RE0LD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_5333_07 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RG_1RE0LF_0LD1LE_1RA1LD_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5333_08 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RG_1RE1RA_1LF0LE_1RG1LE_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5333_09 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RE_0LC0RG_1LF1LE_1RA0LE_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5333_10 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RF_1LE0RG_1RA0LF_1LE1LF_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5333_11 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RF_1LE1RA_1RG0LF_0LE0LA_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5333_12 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_0LD0LE_1RB1LF_0LE1LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5333_13 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_0LD0LE_1RF1LE_1RC1LD_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5333_14 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_0RE1RE_1LF0LE_0LA1LF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
