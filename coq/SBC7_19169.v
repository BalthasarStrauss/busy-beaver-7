(* SBC7_19169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19169_00 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD0RA_1RE0LD_1LB---_0LA0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD0LA_1LE0RD_1RB---_0RA0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19169_01 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD0RA_1RE0LD_1LB---_0LA0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD0LA_1LE0RD_1RB---_0RA0RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19169_02 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1RC_1RE0LC_---1RA_0LB1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19169_03 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1RC_1RE0LC_---1RA_1LG1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_19169_04 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LD_1RE1LC_0RB1LC_1LA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [1] [1] [1] [1] [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19169_05 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RD_1RB0LE_1LD1RC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19169_06 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RD_1RB0LE_1LD1RC_0RC1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19169_07 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RD_1RB0LE_1LD1RC_1RE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19169_08 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RD_1RB0LE_1LD1RC_1RE1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19169_09 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RD_1RB0LE_1LD1RE_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19169_10 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RD_1RB0LE_1LD1RE_0RC1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19169_11 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RE_1RB0LC_0LB0LC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0100 d1=0101 d1a=1 *)
Lemma sbc7_19169_12 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0RG_1LF0LE_0RD1LA_1RA0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0LG_1RF0RE_0LD1RA_1LA0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [0] [1] [0] [0;1;0;0] [0;1;0;1] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19169_13 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1RE_1RF1LE_0LC0LE_0RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19169_14 : ~halts (TM_from_str "1RB0RF_1RC1RA_1RD0LC_1LE1RG_1LC1RF_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
