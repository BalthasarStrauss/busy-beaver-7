(* SBC7_14097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14097_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LG_0LA---_1LA1RE_1RG1RC_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14097_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RB_1LA1LB_0LA1RD_---1RG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14097_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RB_1LA1LB_0LA1RD_---1RG_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14097_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_0LC---_1LG0RF_0RA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14097_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_0LC---_1LG0RF_0RA1LD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14097_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_0LC---_1LG0RF_0RA1RF_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14097_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_0LC0LC_1LD0LC_0RG---_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RA_0RC0RC_1RD0RC_0LG---_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14097_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_0LC0RG_1LD0RF_0RA---_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14097_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_0LC1LD_1LG0RF_0RA---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=11001 d1=10001 d1a=1 *)
Lemma sbc7_14097_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_1LC0RG_0LC0LF_1LD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RA_1RC0LG_0RC0RF_1RD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1] [1] [1;1;0;0;1] [1;0;0;0;1] [1;1;1;0;0] [1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14097_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD---_1RA0LA_0RF1RE_1LC0RG_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14097_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_1LA1RD_0RB0RF_0LC---_1RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14097_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0LF_1RE0RA_1LC1RA_1LD1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14097_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RB_1RE0LE_1LA0RF_0LD---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14097_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RB_1RE0LE_1LA1RF_1LA---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
