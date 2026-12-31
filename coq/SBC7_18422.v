(* SBC7_18422.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18422) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18422_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD0RC_1LE1RB_0LF---_1LG0LA_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18422_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LE1RA_0RC---_0LG0RB_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18422_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LB---_1RF0LD_0RG0RF_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18422_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LB---_1RF0LG_0RG0RF_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18422_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LB0RE_1RF0LD_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18422_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE0RG_1RF0RE_1RA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18422_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE0RG_1RF1RG_1RA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18422_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF0RE_1RA0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18422_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF0RG_1RA0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18422_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF0RG_1RA0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18422_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF1RG_1RA0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_18422_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RC_1RF1RG_1RA0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18422_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0RE1RG_1RF0RE_1RA0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18422_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_0LE0LD_0RF1RC_1LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18422_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_0LE0LD_0RF1RC_1LB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
