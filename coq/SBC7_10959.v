(* SBC7_10959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10959_00 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0RD_0LE0RF_1LB---_0RA1LC_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10959_01 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0RD_0LE0RF_1LB---_0RA1LC_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10959_02 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0RD_0LE0RF_1LB---_0RA1LC_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10959_03 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RE_0LE0RB_1RA1RF_1LG1RD_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10959_04 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RE_1LE0LC_1RF1LC_0RC0RG_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10959_05 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_0LE0RB_1LF1RE_1RC0LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10959_06 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_1LE0RB_1RC0LF_0RC1RD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10959_07 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_1LE0RB_1RC0LF_1LE1RD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10959_08 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_1LE0RB_1RC0LF_1LE1RD_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10959_09 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_1LE0RB_1RC0LF_1LE1RF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10959_10 : ~halts (TM_from_str "1RB1RC_0RC---_0LD0RG_1LE0RB_1RC1LF_0RF0LD_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_10959_11 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RE_1LE1LF_0RF0RC_1LG1LB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0RD1LE_1RE1RF_0LF0LC_1RG1RB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10959_12 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1LE0RB_0LF1LE_1RB0RC_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10959_13 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0RB_0LF1LE_1RB1LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10959_14 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RF_1RF0LC_0RA1LG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
