(* SBC7_19270.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19270) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19270_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB0RA_1RG0LE_0RF1LC_1LC1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19270_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1LG_0LE1LD_1RF1RA_0RC---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19270_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_0LE1LD_0RF1RA_0LA---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19270_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_0LE1LD_0RF1RA_0LA---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19270_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB1RA_0LE1LD_1RF1RA_1RC---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19270_05 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LC1RD_0RE1LF_1LF1RB_0LB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19270_06 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LC1RD_0RE1LF_1LF1RB_0LB1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19270_07 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LC1RD_0RE1LF_1LF1RB_0LB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19270_08 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD0RA_0LE1LF_1LB0RC_1LB---_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19270_09 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD0RA_0LE1LF_1LB0RE_1LB---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19270_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_0RD0RA_0LE1LF_1LB0RF_1LB---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19270_11 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB---_1RF0LE_1LD1RE_0LA1RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19270_12 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0LE_0LE1LE_1LB1RF_0RA---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19270_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_---1LE_1LF0LG_0LA1RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB0LF_---1RE_1RF0RG_0RA1LG_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19270_14 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_0LA0LE_0LC---_0RA1RC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
