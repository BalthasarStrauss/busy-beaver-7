(* SBC7_1034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_1034_00 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_0RE1LB_1LC0RA_1RC1RG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_1034_01 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RG_0LA0LB_1LE1RE_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1034_02 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RG_0LA0LB_1LE1RE_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1034_03 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RG_0LA0LB_1LE1RE_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1034_04 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1LA_1LE0RG_0LB0RC_1RE0LF_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1034_05 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1LA_1LE0RG_0LB0RC_1RE0LF_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1034_06 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RG_1LE0RC_1RB0LD_0LA1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1034_07 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RG_1LE0RC_1RB0LD_0LA1LF_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1034_08 : ~halts (TM_from_str "1RB---_1RC1LG_0LC1RD_0RE0LF_1LF0RF_0LB1LA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0RC1LD_0LE0RF_1RF0LF_0RB1RA_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1034_09 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0LB_1RE1LC_0RF0RE_0LA0RD_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1034_10 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0LB_1RE1LC_0RF0RE_0LA0RD_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1034_11 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0LD_1RF1LE_0LD0LB_0RG0RF_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1034_12 : ~halts (TM_from_str "1RB---_1RC1LG_0LD0RA_0LG0RE_1LF0LD_1RB0LE_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0RD0LA_0RG0LE_1RF0RD_1LB0RE_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1034_13 : ~halts (TM_from_str "1RB---_1RC1LG_0LD1LA_0RG0LE_0LF0RE_1RD1LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0RD1RA_0LG0RE_0RF0LE_1LD1RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1034_14 : ~halts (TM_from_str "1RB---_1RC1LG_0LD1LA_0RG0LE_0LF0RF_1RD1LC_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0RD1RA_0LG0RE_0RF0LF_1LD1RC_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
