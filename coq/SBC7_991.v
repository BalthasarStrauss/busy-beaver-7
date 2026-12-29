(* SBC7_991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_991_00 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LE_1RE0RA_1LF0RC_0LB0LG_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_991_01 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LF_1LE0RA_1RE0LF_1LG0RA_0LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_991_02 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0LE0RA_0RA1LF_0RD0LG_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_991_03 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0LE0RA_1LF0RD_0RD0LG_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_991_04 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0LE0RA_1LF0RD_0RD0LG_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_991_05 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0LE0RA_1LF1LF_0RD0LG_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_991_06 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0LE0RA_1LF1LF_0RD0LG_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_991_07 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0LE0RA_1RD1LF_0RD0LG_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_991_08 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_1LE0RA_0RC1RF_0RD1LC_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_991_09 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_0LE0LF_0LG1LB_0RC1LE_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_991_10 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_0LE0LF_0LG1LB_0RC1LE_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_991_11 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RA_1RE0RF_1LB0LF_0RC1LG_0LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_991_12 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RB_1LE0LG_1LA1LF_1LG1RC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1LD0LB_1RE0RG_1RA1RF_1RG1LC_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_991_13 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0RG_1RE0LG_1LF0RA_0RE0LD_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_991_14 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LB_0RE0RA_1LF0RC_0LG0LE_1RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
