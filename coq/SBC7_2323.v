(* SBC7_2323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2323_00 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2323_01 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2323_02 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2323_03 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RE_1LE1RF_0LF1RA_0RG1LE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2323_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LC_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2323_05 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LE_1LE0RE_0LG0RF_0RD1LA_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RE_1RE0LE_0RG0LF_0LD1RA_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2323_06 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LE_1RF0LC_0RF1RC_1RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2323_07 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RC_1LE0LA_1RF0RA_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2323_08 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RD_0RF0LE_1LG1RF_0LA0RB_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2323_09 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RD_1RF0LE_1LG0RB_0RE0RG_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2323_10 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RD_1RF0LE_1LG0RB_0RE1RB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2323_11 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LC_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2323_12 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LC_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2323_13 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LE_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2323_14 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_0LA0LE_1LD0RB_1RG0LE_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
