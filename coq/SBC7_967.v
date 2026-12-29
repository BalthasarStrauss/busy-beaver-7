(* SBC7_967.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 967) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_967_00 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RC_0LE0RA_1RF1RG_1RD0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_967_01 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RC_1LD1LE_1LG0LF_1LE0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LC_1RD1RE_1RG0RF_1RE0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_967_02 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_967_03 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_967_04 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RE_1LE0RA_0RF0LE_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_967_05 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RE_1LE0RA_0RF1RD_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_967_06 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RA_1RF0LE_0LA0LF_1LE0LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LA_1LF0RE_0RA0RF_1RE0RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_967_07 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_0LE1RB_0LA1LD_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_967_08 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_0LE1RB_0LA1LD_0LA0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_967_09 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_1RG0LE_0LF1LE_1RD0LG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_967_10 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1RF0LE_1LD1LE_0RA1RG_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_967_11 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RE_1LF0LE_0RG0RA_1RB0LC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LE_1RF0RE_0LG0LA_1LB0RC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_967_12 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_0RD0LE_1RA0LF_1LC1LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_967_13 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LE_1LE1RE_0RC1LF_0LE1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RE_1RE1LE_0LC1RF_0RE1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_967_14 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RC_1LE1RG_1RB1LF_0LD0LD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
