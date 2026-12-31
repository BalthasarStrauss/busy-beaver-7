(* SBC7_17339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17339_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17339_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17339_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_17339_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LE_0LA0LC_0RF1RE_1LA0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17339_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB0LE_1LF1LF_1LC---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB0RE_1RF1RF_1RC---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17339_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RB0LE_1LG1LF_1LC---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LB0RE_1RG1RF_1RC---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17339_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RA0LE_0LD1RC_0RB0LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17339_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RA0LE_0LD1RC_0RB0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17339_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RA0LE_0LD1RC_1LC0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17339_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RA0LE_0LD1RC_1LC0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17339_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RA0LE_0LD1RC_1LG0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17339_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_1RA0LE_0LD1RC_1LG0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17339_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LD_1LE1RF_0LA1LE_1RG---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17339_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF1RB_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17339_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_0LC---_0LF1LE_1RG1RB_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
