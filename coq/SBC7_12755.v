(* SBC7_12755.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12755) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_00 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LB0RF_0LA1RB_1RG0RC_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_01 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD---_1LE0RF_0LA0LE_1RG0RC_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12755_02 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RC_1LB0RF_0LA1RB_1RG---_1RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_03 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1RF_0LD1LE_0LA---_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_04 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RA_1LE0LA_0RD1RD_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_05 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RD_0RG---_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_06 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD0LG_0RC---_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_07 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD0LG_0RC---_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_08 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD0RG_0RC0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_09 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1LF_0RC1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_10 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_0RD1RG_0RC1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_11 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA0RF_1LF1RB_0RC1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12755_12 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1LA_0RD0RF_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12755_13 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD1RE_0LA1RA_0LD0RE_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12755_14 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD0RC_1LE1RB_0LA0LE_1RG1RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
