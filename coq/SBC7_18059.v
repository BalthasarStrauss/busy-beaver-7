(* SBC7_18059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_00 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_0LG1RE_1LE0LF_1LD1RE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18059_01 : ~halts (TM_from_str "1RB---_1RC0RD_0RD0LA_0LE1RG_1LF0RC_0LB0LG_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_18059_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LB1RA_0LG1RE_1LF0LC_0LA0LD_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_18059_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LB1RA_0LG1RE_1LF1RB_0LA0LD_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18059_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LC1RD_0RG1LE_0LF0LD_1RD1LE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF1LE_0RG0LC_0RB0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_1RG0LE_1LD0LF_0RB0RA_1LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_07 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LF0LE_1LD1RE_0RB0RA_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LF1LE_0RE0LC_0RB0RA_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_09 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_1LE1RD_0LF0LD_0RB0RA_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_10 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_1LE1RD_0LG1LF_0RF0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_11 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_0LE1RD_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18059_12 : ~halts (TM_from_str "1RB---_1RC0RF_0LC0LD_0LE1LD_1RE1RB_1RG0RG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_18059_13 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_1LB1LE_0RC0LF_1LC1RA_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18059_14 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_---1RE_1LF1RE_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
