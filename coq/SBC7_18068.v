(* SBC7_18068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18068_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF0RD_1LE---_1LF0RC_0RA0RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18068_01 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_0RE1RG_1RF0RE_1LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18068_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_0LD0RG_1LE0RE_0LA1RF_0RD0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18068_03 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_1LE1RF_0RD0RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18068_04 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD1RF_1RG---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18068_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1LE1RF_1RG0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18068_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE1RF_0RF0LE_0LG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18068_07 : ~halts (TM_from_str "1RB0LB_0RC0LC_1LD1RE_1RC1LF_1RC0RG_---0LA_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18068_08 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0LA_1RG0RB_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18068_09 : ~halts (TM_from_str "1RB0LB_0RC0LD_1RD0RC_1LE1RB_1LG0LF_0LA1RE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18068_10 : ~halts (TM_from_str "1RB0LB_0RC0LE_1LD1RA_0LA0LB_0RF1RE_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18068_11 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA0LD_1RG0RC_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18068_12 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA0LD_1RG0RG_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18068_13 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA1RA_0RG0LG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18068_14 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1LG_1LB0RF_0LA0LD_1RC0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
