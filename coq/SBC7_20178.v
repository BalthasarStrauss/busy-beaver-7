(* SBC7_20178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20178_00 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD1RF_1LB1RE_0LB0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20178_01 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LD1RF_1LB1RE_0LG0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20178_02 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0RA_1LF1LE_---1RA_1RE1LG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20178_03 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0RA_1LF1LE_---1RA_1RE1LG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20178_04 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_1RG0LE_---1LF_0RB0LE_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20178_05 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RA_1RG0LE_---1LF_0RB0LE_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20178_06 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RF_0LE0RA_1LF0LE_1RG1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RC_1RD0LF_0RE0LA_1RF0RE_1LG1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20178_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA0RF_0RE1LF_1LF1RB_0LB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20178_08 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB0LE_1RE1LC_0LF---_0RG1RF_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20178_09 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB0LE_1RF1RE_0LF---_0RG1LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20178_10 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LB1LG_1RE1LC_0RF---_0RA0RG_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20178_11 : ~halts (TM_from_str "1RB1RD_1RC0LD_0RD0RA_0LE1LE_1LB0RF_1LB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20178_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_0RD0RA_0LE1LE_1LB0RF_1LG0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_20178_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_0RD1RC_1LE0LG_0RA1LF_0LB---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20178_14 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RE_0LC1LE_1RF0LC_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
