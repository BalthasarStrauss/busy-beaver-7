(* SBC7_13343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13343_00 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RF_0LA1RA_0RC1RE_1RE1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13343_01 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_---0LA_1RC0RF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13343_02 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_0LA0LA_0RC0RF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13343_03 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_0LF0LA_1RC0RF_0RG1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13343_04 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_0RA0LA_0RC0RF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13343_05 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_0RC0LA_1RC0RF_0RG1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13343_06 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_0RF0LA_1RC0RF_0RG1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13343_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_0RG0LA_1RC0RF_---1RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13343_08 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_1LD0LA_1RD0RF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13343_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD1LE_1RB0LA_1RC0RF_0RG1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13343_10 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0LF_1LA1LF_1RD0LE_---0RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13343_11 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0LG_1LA0LF_1RD0LE_0RC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13343_12 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RC_1LE1RG_0RF1RE_1LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13343_13 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RD_1LE1RG_0RF1RE_1LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13343_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LA0LF_1RD1LF_0RB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
