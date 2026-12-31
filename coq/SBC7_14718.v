(* SBC7_14718.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14718) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14718_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RE_0LF1RB_1RF1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14718_01 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RE_0LF1RB_1RG---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14718_02 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RE_0LF1RB_1RG---_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14718_03 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RE_1LF1RB_1RF1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14718_04 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RE_1LF1RB_1RG---_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14718_05 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RE_1LF1RB_1RG---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_14718_06 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RG_0LF1RB_1RE1RF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14718_07 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RG_0LF1RB_1RF0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14718_08 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RG_0LF1RB_1RF1LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14718_09 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RG_0LF1RB_1RF1LE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14718_10 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB0RG_0LF1RB_1RF1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=111 *)
Lemma sbc7_14718_11 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RE_1LF1RB_1RD0LG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14718_12 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RE_1RE1RF_0LA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14718_13 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RE_1RE1RF_0LC0RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14718_14 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RE_1RE1RF_0LC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
