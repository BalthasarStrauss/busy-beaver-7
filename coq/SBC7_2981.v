(* SBC7_2981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2981_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LC1RD_0LE0RC_1LA0RF_0RG---_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2981_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LC1RD_0LE0RC_1LA0RF_0RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2981_02 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LB0RF_0RC0LA_1RE0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2981_03 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LB0RF_0RC0LA_1RE0RG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2981_04 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LB0RF_0RC0LA_1RE0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2981_05 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LB0RF_0RC0LA_1RG0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2981_06 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LF_1RE0RG_0LB---_0RC0LA_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2981_07 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RD_0LE0RC_1LA0RF_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2981_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RD_0LE0RC_1LA0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2981_09 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RD_0LE0RC_1LA0RF_0RG---_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2981_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RD_0LE0RC_1LA0RF_0RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2981_11 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RF_1LA0RE_0LD---_1RG0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2981_12 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RF_1RE1LA_0LD---_1RG0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2981_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RG_0LE0LF_0RB1LA_0LC---_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2981_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD1RG_0RE1LA_1LF---_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
