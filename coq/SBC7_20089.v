(* SBC7_20089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20089_00 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RE0LD_1LA1LC_1RF0RG_1LC1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20089_01 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RE0LD_1LA1LC_1RF0RG_1LC1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20089_02 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RE0LD_1LA1LG_1RF0RB_1LC1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20089_03 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RE0LD_1LA1LG_1RF0RB_1LG1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20089_04 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RG0LD_1LA1LC_1RF---_1LC1RC_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20089_05 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RG0LD_1LA1LC_1RF---_1LC1RC_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20089_06 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA0LF_0LG0LC_---0RG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20089_07 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA0LF_1LG0LC_---0RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20089_08 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA1LC_1RG0RF_0LB0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20089_09 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RF0LD_0RE1LB_1LB0RE_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20089_10 : ~halts (TM_from_str "1RB1RC_0LC1RF_0LE0RD_1LB---_1RD0LC_0RA0RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20089_11 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RD1LB_1LD1RE_0RA0RD_0RG0LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20089_12 : ~halts (TM_from_str "1RB1RC_0LC1RG_0LE0RD_1LB0RF_1RF0RD_0RG---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20089_13 : ~halts (TM_from_str "1RB1RC_0LC1RG_0LE0RD_1LB0RF_1RF1RB_0RG---_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20089_14 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF0LD_0RE1LB_1LB---_0RA0RB_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
