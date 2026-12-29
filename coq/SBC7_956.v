(* SBC7_956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_956_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE0LD_0LF0RG_1RB0LC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=- *)
Lemma sbc7_956_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE0LD_0LF0RG_1RF0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_956_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1RE0LD_0LF0RG_1RB1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_956_03 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LE_0LD1LC_1RA1LF_0RG1RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_956_04 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LE_1LC1LC_1RA1LF_0RG1RF_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_956_05 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RF_0RE0RB_1LD0LF_1LG0RC_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_956_06 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RF_0RE0RB_1LD0LF_1LG1RC_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_956_07 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RG_1LE0LG_1RG0LF_1RA0LD_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_956_08 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1LE_1LC1RA_1RG0LF_0RG0LE_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_956_09 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LE_1LE0RB_0LF0LD_1RC0LG_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RE_1RE0LB_0RF0RD_1LC0RG_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_956_10 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RA_1RE0LG_1RF0LD_1LE1RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_956_11 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RD_1LE1RG_1LF1RF_0LA0LG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_956_12 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RE_1LE1LG_1LF1RA_1RB0LD_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_956_13 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RG_1LE0LC_1LF0LA_1RB0LD_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_956_14 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RG_1LE1LE_1LF0LA_1RB0LD_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
