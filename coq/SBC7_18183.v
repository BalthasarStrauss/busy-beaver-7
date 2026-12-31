(* SBC7_18183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18183_00 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18183_01 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE0RD_1RA0LF_0LB1LD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18183_02 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE0RD_1RA0LF_0LB1LD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18183_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE0RD_1RA0LF_0LB1LD_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18183_04 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RC_1LA0RG_1RD0LF_1LE0LD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18183_05 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0RB0RA_0LF1RD_1RG0LB_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18183_06 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_0RB0RB_0LF0RD_0RG0LB_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18183_07 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RB0RA_0LF0RD_1RD0LG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18183_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RB0RD_0LF0RD_1RE0LG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_18183_09 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RG_0RB0RD_0LF1LD_0LG0LG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18183_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RG_0RE0RB_1RC0LF_1LE1RD_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18183_11 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RC_1LE1RB_0LA0LF_1LF0RG_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18183_12 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RC_1LE1RB_0LA0LF_1LF0RG_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18183_13 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_1LE1RB_0LA0LF_1LF0RG_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18183_14 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0RA_1RF0LB_0LF1RB_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
