(* SBC7_6841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6841_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0RD1LE_0LF0LD_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6841_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0RE1LE_0LF0LD_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6841_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_0RF1LE_0LF1LE_1RF1RA_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6841_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1LA1LE_1LF0LD_1RA1RF_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6841_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1LA1LE_1LF0LD_1RA1RF_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6841_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1LA1LE_1RF0LG_1LA1RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6841_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RA1LE_1RF0LG_1LA0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6841_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RA1LE_1RF1LA_1LA0RD_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6841_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RE1LD_1RF1LB_0RA1RA_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6841_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RF1LE_0LF1LE_1RD1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6841_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RG1LE_0LF0LD_1RG1LF_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6841_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RG1LE_0LF1LD_1RA1RA_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6841_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RG1LE_1RE1LF_1RB1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6841_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB0LA_---1LE_0LF1LE_1RF1RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6841_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB0RA_1RE1LD_1RF1LB_---1RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
