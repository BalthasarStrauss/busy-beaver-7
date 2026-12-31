(* SBC7_18842.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18842) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LG_1LF0RF_1RG0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LG_1LF1RC_1RC0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LG_1LF1RC_1RG0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LG_1LF1RG_1RC0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LG_1LF1RG_1RG0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_18842_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0RD_1LF1RE_0RD0LE_0LG0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18842_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LE0RD_1RF1LC_0LD1LC_1RA---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18842_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LE0RD_1RF1LC_0LD1RE_1RA---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF0LD_0LE---_0RB1LC_1LG0RF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF0LD_0LE---_0RB1LC_1LG1RF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_1LF0RF_0RF0LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18842_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_1LF0RF_1RG0LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18842_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB0LB_---1LF_1RA0RC_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18842_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB0LB_---1LF_1RA1RC_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18842_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_0LB1LG_---1LF_1RA0RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
