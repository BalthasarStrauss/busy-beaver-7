(* SBC7_18000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18000_00 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_0RE0RG_1RF0RE_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18000_01 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_0RE0RG_1RF0RG_1LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_18000_02 : ~halts (TM_from_str "1RB0LB_0LC1RD_1RE0LD_0RE1LF_1RA0RG_0LB0RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18000_03 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LA0LD_0RE0RA_1RF0RE_1LA0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18000_04 : ~halts (TM_from_str "1RB0LB_0RC---_1RD1RE_0LE0LE_0RG1LF_0LA0LD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18000_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD1RF_1RG---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18000_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1LE1RF_0RD0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18000_07 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1LE1RF_1RB0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18000_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD1RB_0RG---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18000_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RG_0LG0LF_0RE0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18000_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE1RG_0LA0RF_0RG1LG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18000_11 : ~halts (TM_from_str "1RB0LB_0RC0LC_0LD0RF_1LE1RB_0LA1LA_1RG---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18000_12 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1RC1LG_0LF0RF_1LD1RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18000_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1LD_0RF0RG_1RA0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18000_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LA1LD_0RF0RG_1RA0LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.
