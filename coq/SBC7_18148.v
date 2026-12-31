(* SBC7_18148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18148_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LF_1LG---_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18148_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LG_1LA---_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18148_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LE1RD_1LE0RG_1RF0LC_---1RG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18148_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LA0LB_1RF---_0LC0RG_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18148_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LA0LB_1RF---_1LA0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18148_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LA0LD_1RF---_0LC0RG_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18148_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LA0LD_1RF---_1LA0RG_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18148_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RC1RD_1LE0RG_---0LF_0LC1RD_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18148_08 : ~halts (TM_from_str "1RB0LD_0LC0RF_---0LD_1RE1LD_1RF1LC_1RA1RG_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18148_09 : ~halts (TM_from_str "1RB0LD_0LC0RG_0RA0RD_0RE1RC_0LF0RG_1LA1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18148_10 : ~halts (TM_from_str "1RB0LD_0LC1LF_---0LD_1RE1LB_1RA0RF_1LG1RE_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18148_11 : ~halts (TM_from_str "1RB0LD_0LC1RE_---0LD_1LA1LD_1RA1RF_1RG0RG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18148_12 : ~halts (TM_from_str "1RB0LD_0LC1RE_---1RD_1LA1RB_1LB1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18148_13 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA0LD_0RB1RC_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18148_14 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RA0LD_1LA1RD_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
