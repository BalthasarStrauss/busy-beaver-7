(* SBC7_15124.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15124) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15124_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LE0LE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15124_01 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LE0RE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15124_02 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LE1RA_0LF1LE_1RF1RA_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15124_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_1RE0LE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15124_04 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0LA_0RD1RE_1LF0RB_---0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15124_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RD_0LE1RA_1RF1LE_---1RG_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15124_06 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RG_0RB1RE_1LF0RB_1RA1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15124_07 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RA_0RB0LF_1RC0RD_0RG0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15124_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD---_1LE0LA_0LF1LE_1RF1RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15124_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD---_1LE0LA_0LF1LE_1RF1RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15124_10 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD---_1LE0RA_1RA1LF_0LD0RF_1RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD---_1RE0LA_1LA1RF_0RD0LF_1LG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15124_11 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0RF_1LB0RF_1LC0LB_1RA1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15124_12 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1LE_1LE1RA_1RG1RF_0RA1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15124_13 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RF_1LB1RF_0LF1LC_1RA1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15124_14 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LC1LD_0LE1LB_1RA0LF_1LD0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_0RC1RD_0RE1RB_1LA0RF_1RD0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
