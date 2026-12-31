(* SBC7_17332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17332_00 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17332_01 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17332_02 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17332_03 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17332_04 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1LF_1LE0LF_0LB0RC_0RD0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17332_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17332_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1LA1LE_1LF0LF_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17332_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1LG1LE_1RF0LD_1RA1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17332_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1LG1LE_1RF0LD_1RA1RF_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17332_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RA1LE_1LF1LA_1RA0RD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17332_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_1LF1LB_1RA0RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17332_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0RD_0RF1LE_1LC0LD_1LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17332_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0RD_1RF1LE_1LC0LD_1RG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17332_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0RE_1LB1RD_1LF---_1RA0RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_17332_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LC_1RE1LB_1RE1RF_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.
