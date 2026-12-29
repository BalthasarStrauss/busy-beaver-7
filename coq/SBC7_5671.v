(* SBC7_5671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5671_00 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1LE_1RF1LA_1LA0RG_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5671_01 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1LE_1RF1LA_1LA0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5671_02 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1LE_1RF1LA_1LA0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5671_03 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1LE_1RF1LA_1LA0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_5671_04 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_1LA1LE_0LF0RG_1RG1LF_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5671_05 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_1LG0LE_0RF1RD_1RA0RF_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_5671_06 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_1RF1LE_1LD1LA_1RG0RB_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5671_07 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB1RD_1RG1LE_0LF---_1LB1LA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5671_08 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB1RD_1RG1LE_0LF---_1LB1LA_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5671_09 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5671_10 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5671_11 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5671_12 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5671_13 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5671_14 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LC1RD_0RE0LF_1LF1RG_0LB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
