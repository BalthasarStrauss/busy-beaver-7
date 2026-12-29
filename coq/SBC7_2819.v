(* SBC7_2819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2819_00 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RA_0RG1LE_1RF1LE_0LA1RG_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2819_01 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RA_0RG1LE_1RF1LE_1LD1RG_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2819_02 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RB_1LE1RD_0LG1LF_0RA0LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LB_1RE1LD_0RG1RF_0LA0RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2819_03 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RD_0LF0LE_0RF1LB_1RG1LC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LD_0RF0RE_0LF1RB_1LG1RC_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_2819_04 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RD_0RE0LC_1RA1LF_0LG0RC_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=111010 d1a=111 *)
Lemma sbc7_2819_05 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RF_0LF1LE_1LA0RA_1RA0RG_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2819_06 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1RF0RF_1LG0RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2819_07 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1RG0RF_---0RC_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2819_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_0LA1LD_1RG0RF_---0RC_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2819_09 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RE_1LE1RD_0LG1LF_0RA0LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LE_1RE1LD_0RG1RF_0LA0RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2819_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RF_1RG1LE_0LC1LF_1RA0RD_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2819_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RG_1LE0RD_0LF0RE_0RB1LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=- *)
Lemma sbc7_2819_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LD_1LE1RG_1LF0LE_0LA0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2819_13 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_0LE0RG_1LF1RE_0RE0LA_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_2819_14 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE0RA_0LA0LF_0RA0LG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
