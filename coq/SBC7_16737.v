(* SBC7_16737.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16737) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16737_00 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD0RE_1LE0LG_1RB1LC_1RA0RF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16737_01 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RA_1RE0LD_1LE0LA_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16737_02 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_---1LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16737_03 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_---1LG_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16737_04 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_---1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16737_05 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_---1LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16737_06 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_---1RC_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16737_07 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_---1RC_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16737_08 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_---1RC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16737_09 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_0LA1RF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16737_10 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_0LD1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16737_11 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_0RA1LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16737_12 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA---_0RD1RF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16737_13 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA1LG_---1LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16737_14 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA1LG_---1RC_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
