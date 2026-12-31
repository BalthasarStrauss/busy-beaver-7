(* SBC7_13213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_00 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE0LE_0RG0LF_1RC1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13213_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RE_0RF---_0LD1RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA---_1RF0RG_1RA0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_03 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0LF_0RD1RD_0RG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13213_04 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0LB_0RG---_1RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13213_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_1LC0RD_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1LF_0RD0LB_0RF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_07 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD0LA_0LG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD0RG_0LF0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RF_0RD0RG_0LF0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA1RG_0RF0RD_0LC0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_11 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RG_0LE0RB_0RF1RF_0LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13213_12 : ~halts (TM_from_str "1RB0LB_0RC0LB_1RD---_1LE0RE_0RG0LF_1RG0LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13213_13 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0LE_0LA0RG_0RF0RE_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13213_14 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LE_0LA1RF_0RD1RB_0RG---_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
