(* SBC7_11060.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11060) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11060_00 : ~halts (TM_from_str "1RB1RC_1LA0RF_---0LD_1RE1LD_1RF1LC_1RA1RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11060_01 : ~halts (TM_from_str "1RB1RC_1LA0RF_---0LD_1RE1LD_1RF1LC_1RA1RG_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11060_02 : ~halts (TM_from_str "1RB1RC_1LA0RF_---0LD_1RE1LD_1RF1LC_1RA1RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11060_03 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_0LE0LD_0RB1RB_1RG1RA_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11060_04 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_0LE0LD_0RB1RB_1RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11060_05 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_0RB0LE_1LA0LB_1RG1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11060_06 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_0RB0LE_1LA0LB_1RG1RA_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11060_07 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_0RB0LE_1LA0LE_1RG1RA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11060_08 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_0RB0LE_1LA0LE_1RG1RA_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11060_09 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_1LE0LD_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_---1RD_1RE0RD_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11060_10 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_1LE0LD_1RB0RG_1RE1RA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11060_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_1LE0LD_1RB0RG_1RE1RA_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11060_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LB1LD_1RF1RE_0LC0LE_1LE0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_0RB1RD_1LF1LE_0RC0RE_1RE0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11060_13 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LD1RD_0LE0LE_1RF1LB_1RG1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11060_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LD1RD_0LE0RC_1RF1LB_1RG1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
