(* SBC7_9555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9555_00 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LA_1LE1RA_0LF1RF_0LA0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9555_01 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LF_1LE1RA_0LF0RG_0LA0RE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9555_02 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LF_1LE1RA_0LF0RG_0LA0RE_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9555_03 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LF_1LE1RA_0LF1RF_0LA0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9555_04 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RA_0LF1RE_0LA0LA_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9555_05 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RA_0LF1RE_1RE0LA_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_9555_06 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RA_0LF1RF_0LA0LE_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9555_07 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RA_0LF1RF_0LA0RE_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9555_08 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RA_0LF1RF_1RE0LA_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9555_09 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9555_10 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9555_11 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9555_12 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9555_13 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RC_1LD1LE_1LG0LF_1LE0LA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_0LD1LC_1RD1RE_1RG0RF_1RE0RA_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9555_14 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RF_0LE0LB_0LA1LE_0RC0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
