(* SBC7_7144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_7144_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LD1LD_1LE0RG_0RA0LB_0LF1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0RD1RD_1RE0LG_0LA0RB_0RF1RD_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7144_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LD1RC_1RA0LE_---1LD_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE0LG_1LA1RA_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE0LG_1LE1RA_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE0LG_1RA0RC_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE0LG_1RA1RA_1RC0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE1LG_1LA1RA_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_07 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE1LG_1LE1RA_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_08 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE1LG_1RA0RC_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0LD_1RE1LG_1RA1RA_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE0RD_1RC1RE_0LF1RG_1LA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1LD_1RE0LB_1RG1RA_0RD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1LD_1RE0RG_---1RA_1RC0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1LD_1RE0RG_---1RA_1RC0RB_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7144_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_0LE1RD_1LA1RE_0RD0LA_0RG0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
