(* SBC7_19618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_0RB0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_0RB1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_0RG1LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19618_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_1LD1RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19618_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_1RB0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_1RG1LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RF_1RB1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RG0LC_0RD0RF_1RB---_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19618_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RG1LE_0RF0LC_1RB1RD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19618_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LC0LE_0RD---_0RG0LC_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LC0LE_0RD---_0RG0RA_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LC0LE_0RD---_0RG0RA_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LC0LE_0RD---_0RG0RA_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LC0LE_1LA---_0RG0RA_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19618_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LC1LE_0RF---_0RG0RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
