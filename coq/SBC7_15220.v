(* SBC7_15220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15220_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RF0LE_1LD1RE_0LA1RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15220_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RG1LE_1LF0LD_1RF1RA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15220_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RG1LE_1LF0LD_1RF1RA_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15220_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB0LA_1RE1LD_---1RF_1RA1LB_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15220_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LE_0LE1LD_1RF1RA_0RB---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15220_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LE_0LE1LD_1RF1RA_0RB---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15220_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LE_0RC1LD_0LF---_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_15220_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LE_1RA1LC_1LF0RF_0RA1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15220_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_---1LE_0LF1LE_1RF1RA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15220_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_1RE1LD_---1RF_1RA1LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15220_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_1RF0LE_1LD1RE_---1RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15220_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD1LF_1LE1RA_0LF0RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15220_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0LE1LD_0LF1LF_1RF0RG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15220_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0LE1LD_1RE0LF_0RG1RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15220_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_0LE1LD_1RF1RA_1RE0LA_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
