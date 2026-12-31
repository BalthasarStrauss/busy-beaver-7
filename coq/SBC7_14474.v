(* SBC7_14474.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14474) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14474_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RE_1LE---_1RB0LF_1RA0LB_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14474_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RF_0LE0RA_0LF0RD_1RA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_14474_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RF_0LE1LA_0LF0RD_1RA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14474_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RF_1LE---_1RA0LF_0LB0LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14474_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RF_1LE---_1RB0LF_1RA0LB_0LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14474_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RF_1LE---_1RB0LF_1RA0LB_0LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14474_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1RF_1LE1RE_1RB0LF_1RA1LD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_14474_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LE_0LC---_1LF1RE_1RG0LC_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14474_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LE_1LC0RF_1LC1LE_1RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14474_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LE_1RE1RA_1LC1LF_0RC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14474_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LE_1RE1RA_1LC1LF_0RC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14474_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD0LE_1RE1RG_1LC1LF_0RC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14474_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1RC_1LE0LB_1LF0RF_1RA0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14474_13 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RD_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14474_14 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RD_0LF0RD_1RG1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
