(* SBC7_19617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_1RG0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19617_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_1RG0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RG_1RC0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF1LG_0RB0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_1RF0RA_1RG0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19617_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RD0LF_1RB1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RD0RF_0LG---_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19617_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RD0RF_0RG---_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19617_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RD0RF_0RG---_0LG1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RD0RF_1LG---_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RD1LF_1RB1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RD1RF_0LG---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RF0RA_1RG0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RG0RF_1RB---_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19617_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RA0LC_0RG0RF_1RB---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
