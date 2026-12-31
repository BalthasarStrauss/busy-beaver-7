(* SBC7_20183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20183_00 : ~halts (TM_from_str "1RB1RD_1RC0RC_0RD1RG_1RE---_0LF0LF_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20183_01 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LD0RG_1RE0LE_1LF1LC_1RG0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20183_02 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0RC_0RB1RE_0LF0LD_1LA1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20183_03 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA0RF_0RB1RE_0LF0LD_1LA1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20183_04 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LB0RG_0RC1LE_0LF---_1LB0LF_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20183_05 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA1RG_1LE---_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20183_06 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA1RG_1LE1RF_0LG0LD_0RE---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20183_07 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA1RG_1LE1RF_0LG0LD_1LE---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_20183_08 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LD1RA_1LF1LE_1LG0RA_1RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E D [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20183_09 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1RG_---1LE_0LG1LF_0LC1LG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20183_10 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA1RG_---1LE_1RC1LF_0LC1LG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20183_11 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD0LE_1LC0RA_1LG0LF_---0LD_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20183_12 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD0LE_1LC0RA_1LG0LF_---0LD_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20183_13 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LF_---0LD_0LA1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20183_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LF_---0LD_0LA1RG_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
