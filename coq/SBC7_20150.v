(* SBC7_20150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20150_00 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE0RG_1LB1LD_0RC1RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20150_01 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE1RF_---1LF_0LA0RG_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20150_02 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE1RG_1LB1LD_0RC1RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20150_03 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE1RG_1RB0LB_0LC0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20150_04 : ~halts (TM_from_str "1RB1RD_0RC0RF_1RD0LD_1LC1LE_1LA1LE_1RB1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20150_05 : ~halts (TM_from_str "1RB1RD_0RC0RF_1RD1LF_1LE1RB_1LC0LE_0LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LF_1LD1RF_1RE1LB_1RC0RE_0RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20150_06 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD---_1LE1LD_1RF0LD_1LD0RA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20150_07 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD---_1RE0LF_1LD0RA_0LG1LF_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_20150_08 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_20150_09 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_20150_10 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD0RF_1LE0LF_0LF0LC_0RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_20150_11 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD0RF_1LE1RB_0LF0LC_0RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20150_12 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD1RA_1RE---_1LE0LF_1LB0LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20150_13 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD1RA_1RE---_1LE0LF_1LB0LG_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20150_14 : ~halts (TM_from_str "1RB1RD_0RC0RG_0RD---_1RE0LF_1LF0RA_1LD1LF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
