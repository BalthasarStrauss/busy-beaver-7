(* SBC7_10758.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10758) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10758_00 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RG_1RE0LE_0RC1LF_0LD0RE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10758_01 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LE_0RE1LG_1LE1RF_0RC0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0RE_0LE1RG_1RE1LF_0LC0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10758_02 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LG_0RE0RC_1LF0RA_0LC0RD_1LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10758_03 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LG_0RE0RC_1LF0RA_0LC0RD_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10758_04 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LG_0RE0RC_1LF0RA_0LC0RD_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10758_05 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RD_1RE1RC_1RF0LG_0LE1LF_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10758_06 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RE_1RE0LF_1LD0RA_1RG1LF_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_10758_07 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RF_1RE1RC_1LF0RA_1LD0LG_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10758_08 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_0LE0LE_0LF1LE_1RF1RC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10758_09 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_0LE0LE_0LF1LE_1RF1RC_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10758_10 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_0LE0LE_0LF1LE_1RG0RB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10758_11 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_0LE0LE_0LF1LE_1RG1RB_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10758_12 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_0LE0LE_0LF1LE_1RG1RC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10758_13 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_1LE0RA_0RF0LE_1LD1LC_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10758_14 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_1LE0RA_0RF0LE_1LD1LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.
