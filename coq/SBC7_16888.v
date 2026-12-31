(* SBC7_16888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_16888_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RA_0LE1LE_1LB0RF_0RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16888_01 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_0RD1RF_1RG0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [0;1;1] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16888_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_0RE1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16888_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_0RG1RF_1RF0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16888_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_---1RF_1RF0RA_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16888_05 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_---1RF_1RF0RA_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16888_06 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_1RF1RE_---0RA_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16888_07 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RD0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LD0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16888_08 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RC_1LB0LF_1LG1LD_0RE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LC_1RB0RF_1RG1RD_0LE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16888_09 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RF_1LB0LG_1LD0RB_1LA0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LF_1RB0RG_1RD0LB_1RA0LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16888_10 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LD0LE_1RG1LC_0RA0LF_0RB---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16888_11 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LD0LE_1RG1LC_0RA1LF_0RD---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16888_12 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LA_0RF1RE_1LB0LD_1RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16888_13 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RC_---1LB_1LF0RB_1RG0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0LC_---1RB_1RF0LB_1LG0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16888_14 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_0RF1RE_1LB0LD_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.
