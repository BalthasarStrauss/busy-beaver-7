(* SBC7_6976.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6976) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_00 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LE1LG_1RF1LE_---0RB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RE1RG_1LF1RE_---0LB_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1LA0LC_0RG---_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1LA0LC_0RG---_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1LA0LC_0RG---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1LA0LC_0RG---_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6976_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1LA0LC_0RG---_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1LA1LF_0RG---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1RA0LC_0RG---_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1RA0LC_0RG---_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1RA0LC_0RG---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1RA0LC_0RG---_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1RA0LC_0RG---_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RB_1LE0RF_1RA1LF_0RG---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LC_0LF---_0LG1LA_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6976_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LC_0LF---_0LG1LA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
