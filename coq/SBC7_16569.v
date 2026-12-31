(* SBC7_16569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16569_00 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16569_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_0LD0LA_1RF1RE_0RD---_1LA0RB_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_0RD0RA_1LF1LE_0LD---_1RA0LB_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16569_02 : ~halts (TM_from_str "1RB1LG_1RC0LD_0LD1LF_0LA0RE_1LF---_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_0RD1RF_0RA0LE_1RF---_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16569_03 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD1RC_1LD1LE_0LF1LA_0LA0RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_0LD1LC_1RD1RE_0RF1RA_0RA0LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16569_04 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD1RC_1LD1LE_0LF1LA_1LB0RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_0LD1LC_1RD1RE_0RF1RA_1RB0LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_16569_05 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB---_1LA0RE_1RF1RB_0RB1RE_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16569_06 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RE_0LA0RB_0RF0LF_0LB0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RB0LE_0RA0LB_0LF0RF_0RB0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A B [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_16569_07 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LB0RE_1LB0LD_1RF---_1RA0RG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16569_08 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0LD_0LA0RE_1RB0LF_0RC---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD0RD_0RA0LE_1LB0RF_0LC---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16569_09 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RA_0LG1LE_1LF1RB_0LA---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16569_10 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LF_0LA0RE_---1LF_0LA0RF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1RF_0RA0LE_---1RF_0RA0LF_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16569_11 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LF_0LA0RE_---1LF_0LA0RF_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1RF_0RA0LE_---1RF_0RA0LF_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16569_12 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LF_0LA0RE_---1LF_0LA0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1RF_0RA0LE_---1RF_0RA0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16569_13 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LF_0LA0RE_---1LF_0LA0RF_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1RF_0RA0LE_---1RF_0RA0LF_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16569_14 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LF_0LA0RE_---1LF_0LA0RF_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1RF_0RA0LE_---1RF_0RA0LF_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
