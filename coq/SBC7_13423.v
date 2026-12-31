(* SBC7_13423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13423_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE0RG_1LF1LD_1RC0LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13423_01 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE1LC_1LF1LG_1RC0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13423_02 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RA_1RE1LG_1LF1LD_1RC0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_13423_03 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0LF_1LE1RG_1LB0RE_0LA1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13423_04 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE0LC_1LF---_0LA0LC_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13423_05 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE0LC_1LF---_0LA0LD_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13423_06 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1LE_1LF---_0LA0LD_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13423_07 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD1LE_1LB1RG_0LF---_0LA1RD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13423_08 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD1RF_1LE1RA_1LB0LG_0LF1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13423_09 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13423_10 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13423_11 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LF_1RG0LE_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13423_12 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LF_1RG0LE_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13423_13 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LG1LF_1RE0RA_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13423_14 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LG1LF_1RF1LC_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
