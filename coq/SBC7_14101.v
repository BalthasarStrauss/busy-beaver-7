(* SBC7_14101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14101_00 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD0LG_1RE1RA_1LC1RF_0RD0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14101_01 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD0LG_1RE1RA_1LC1RF_1RD0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14101_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0LB_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14101_03 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0LB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14101_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0LB_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14101_05 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0LB_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14101_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0LB_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14101_07 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0RB_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14101_08 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14101_09 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0RB_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_14101_10 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0LG_1RD0RB_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14101_11 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0RA_0RD1LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14101_12 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0RA_0RD1LG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14101_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0RA_0RG1LF_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14101_14 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA0RA_0RG1LF_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
