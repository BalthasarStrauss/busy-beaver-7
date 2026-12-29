(* SBC7_6402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6402_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_0LG1RE_1RA1LA_0RC1RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_0RG1LE_1LA1RA_0LC1LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6402_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_0LG1RE_1RE1LA_0RC1RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_0RG1LE_1LE1RA_0LC1LA_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6402_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RF_1LE0LD_1RA0LF_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LF_1RE0RD_1LA0RF_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6402_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_1RE1LD_0LA1RF_0RE0LG_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6402_04 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LA_0RG0LE_1LG1LF_0LE1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6402_05 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LA_0RG0LE_1RB1LF_0LE1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6402_06 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LA_0RG0LE_1RB1LF_0LE1RD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_6402_07 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_1RA0LE_0LA1LD_0RC0LE_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;1;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6402_08 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_1RA1LE_0LC0LC_1RC0RB_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6402_09 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_1RA1LE_0LC0LC_1RC0RF_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6402_10 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LD_0LE0RG_1RF1LE_1LC1RA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6402_11 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LE_1LC1RA_1LG0LA_1RD1RE_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6402_12 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LG_1LE0RD_0RA1LE_0LE0LA_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6402_13 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LG_1LE0RD_0RA1LE_0LE0LF_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6402_14 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LG_1LE0RD_0RA1LE_1RB0LF_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
