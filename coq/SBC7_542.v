(* SBC7_542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_542_00 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0LE_1RE1RA_1LF0RC_0RD0LG_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_542_01 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RB_0RE0LE_1LF0RA_0LE1LG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_542_02 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RB_0RE0LE_1LF0RA_0LE1RG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_542_03 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RB_0RE0LE_1LF0RA_1LC1LG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_542_04 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RB_0RE0LE_1LF0RA_1LC1RG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_542_05 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RB_0RE0LE_1LF1RA_0LE1LG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_542_06 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RB_0RE0LE_1LF1RA_0LE1RG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_542_07 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RB_0RE0LE_1LF1RA_1LC1RG_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_542_08 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RD_1LE1RB_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LD_1RE1LB_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_542_09 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RE_0LE0RF_1LF---_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_542_10 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RE_0LE0RF_1LF0RA_0LG1RC_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_542_11 : ~halts (TM_from_str "1RB---_0RC1RC_0RD1LA_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_542_12 : ~halts (TM_from_str "1RB---_0RC1RC_0RD1LA_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_542_13 : ~halts (TM_from_str "1RB---_0RC1RC_1LB0RD_1LE1RB_0LF0RA_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RB0LD_1RE1LB_0RF0LA_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_542_14 : ~halts (TM_from_str "1RB---_0RC1RC_1LB0RD_1LE1RB_0LF0RA_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RB0LD_1RE1LB_0RF0LA_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
