(* SBC7_18089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18089_00 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RG_1LA1RE_0LF0RC_---1RD_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18089_01 : ~halts (TM_from_str "1RB0LD_0LC---_1LC1RD_0RE0RG_1LF1RC_0LA1LB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18089_02 : ~halts (TM_from_str "1RB0LD_0LC0LF_1RC0RD_0RE0LB_1RF0LG_1LA1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18089_03 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RE1RD_1LA1RB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18089_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RB0RD_1LA1LG_1RF1RA_1RD0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18089_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LB_1RC0LF_1LG0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18089_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LB_1RC1LF_0LG---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18089_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LB_1RC1LF_1LG1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18089_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LB_1RC1RF_0LG---_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18089_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RF_1RC0LE_1RG---_1LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18089_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0RF_1RC1RG_1LB---_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18089_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LE_0RG---_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18089_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC0LG_0LE---_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18089_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RF_1RC1LB_0RG---_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18089_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RA1RD_1LA0LF_1RF---_0LC0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
