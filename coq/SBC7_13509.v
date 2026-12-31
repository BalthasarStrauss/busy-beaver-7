(* SBC7_13509.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13509) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010 d1=011 d1a=- *)
Lemma sbc7_13509_00 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LC_1RE0RF_1RA0LD_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E D [0] [1] [0] [1] [0;1;0] [0;1;1] [1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13509_01 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1RF_1RE1LA_1RC0RE_0RA0RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_02 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LD_1LE1RB_---0LF_0RB1RD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_03 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LD_1LE1RB_---1LF_1RB0RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_04 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LD_1LE1RB_---1LF_1RB1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_05 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LF_0LE---_0RB0RF_1LD1RB_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13509_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LF_1LE0RB_---1LF_0RB1LA_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_07 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0RE_1LC1RF_0LB1LD_0LB0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_08 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0RE_1LC1RF_0LB1LD_1LB0RD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0RE_1LC1RF_0LB1LD_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_10 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0RE_1LC1RF_0LB1LD_1RA1LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13509_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LA_0RE0RB_1LC1LF_0LA---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13509_12 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LD_0RE0LB_1LE1RF_0RD1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_13 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LF_0LE---_0RB0RF_1LD0LC_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13509_14 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LF_1LE1RA_1RB0RF_---1LD_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
