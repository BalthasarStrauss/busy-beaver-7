(* SBC7_7192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7192_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RB_1RE0LA_1LD---_1RA0RG_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7192_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0RB_1RE0LA_1LD---_1RC0RG_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7192_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1LE_0LC---_1RA0LC_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7192_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RG_1LE1LE_1LA0LD_1RB0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7192_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RG_1LE1LE_1RA0LD_1RB0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7192_05 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD---_1RF1LE_1RB0LD_1LA1RG_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7192_06 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD0RF_---1LE_1RA0LF_1RE1LC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7192_07 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD1LF_1RB1LE_0LF0LD_---1RA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7192_08 : ~halts (TM_from_str "1RB1LA_1RC1RG_0LD1RG_---1LE_1RA1LF_0LE0LC_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7192_09 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD---_1LE1LF_1RF1RG_1RA0LD_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7192_10 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LC_0LE0LB_0LF1RA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7192_11 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LC_1LE0RB_0LF1LA_---1LE_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7192_12 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LC_1LE0RB_0LF1LA_---1LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_7192_13 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LC_1LE0RB_0LF1RA_---1LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7192_14 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0LC_1RE0RB_0LF1LA_---1LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
