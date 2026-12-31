(* SBC7_14102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14102_00 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0RF_1LG0LB_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14102_01 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0RF_1LG0RB_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14102_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RD_0LG0LB_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14102_03 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RD_0LG0RB_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_14102_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RD_1LG0LB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14102_05 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RD_1LG0LB_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14102_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RD_1LG0RB_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14102_07 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RG_0RD0RG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14102_08 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0RA0LA_1RD0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14102_09 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0RA0LA_1RD0LG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14102_10 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD0LC_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14102_11 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD0LC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14102_12 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD0LF_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14102_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD1LE_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14102_14 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD1RE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
