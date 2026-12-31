(* SBC7_13617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LA1RF_1RC---_0RG---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LA1RF_1RC---_0RG---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13617_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RC_1RF0LC_1RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RF_1RC1LB_1RG---_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00011 d1=01011 d1a=01 *)
Lemma sbc7_13617_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1LG_1RF---_1RC1RA_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F B [1] [1] [0;1;0] [1] [0;0;0;1;1] [0;1;0;1;1] [0;1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RC_0RF1RG_1LG0LG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC---_0RG---_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13617_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC---_0RG---_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC---_1LD0RG_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LB_0RG---_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RG_1RF1RF_1RC1RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13617_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_1RE1LF_1RC0RE_0RF0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13617_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1LD_0RB1RF_1RC---_0RA0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13617_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1LD_0RB1RF_1RC---_0RA0RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13617_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1LD_0RB1RF_1RC---_0RG0RD_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
