(* SBC7_1051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=011101 d1=011001 d1a=1 *)
Lemma sbc7_1051_00 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RA_0LE0RB_0RC1RF_1LG0LD_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011101 d1=011001 d1a=1 *)
Lemma sbc7_1051_01 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RA_0LE0RB_0RC1RF_1LG0LD_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1051_02 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RE_1LE1RD_1RG1LF_0LG0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LE_1RE1LD_1LG1RF_0RG0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_1051_03 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RA_1LE0RG_0LA0LF_0LD0RF_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_1051_04 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RA_1LE0RG_1LA0LF_0LD0RF_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1051_05 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RF_0RE0RA_1LF0RC_0LG0LE_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1051_06 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RF_1LE0RC_1LG0LF_1LE0RD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1051_07 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RF_1LE0RC_1RG0LF_1LE0RD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1051_08 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RG_1LE0RC_1LF0LD_1LA1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1051_09 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RG_1LE0RC_1RF0LD_1LA1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_1051_10 : ~halts (TM_from_str "1RB---_1RC1RC_1RD1RG_1RE0LF_1LD0RG_1LE0LF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_1051_11 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0RD_0RE0LF_1RF1RG_0LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1051_12 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0RG_1RE0LF_1LD0RB_1LD1LE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_1051_13 : ~halts (TM_from_str "1RB---_1RC1RD_0LB1RA_1LB1RE_1LF0RB_0LD0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_1051_14 : ~halts (TM_from_str "1RB---_1RC1RD_0LB1RC_0RE0LF_1RF1RG_0LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
