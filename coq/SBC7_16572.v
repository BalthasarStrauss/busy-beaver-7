(* SBC7_16572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16572_00 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1LF_0RC0RE_---1LD_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1RF_0LC0LE_---1RD_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16572_01 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1LF_0RC0RE_---1LF_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1RF_0LC0LE_---1RF_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16572_02 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1LF_0RG0RE_---1LF_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1RF_0LG0LE_---1RF_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16572_03 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1LF_1RC0RE_---1LF_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1RF_1LC0LE_---1RF_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16572_04 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1RE_0RE0LE_0LF1LB_0LA0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1LE_0LE0RE_0RF1RB_0RA0LD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16572_05 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD0LA_1LC1RE_1LF0RB_1LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD0RA_1RC1LE_1RF0LB_1RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16572_06 : ~halts (TM_from_str "1RB1LG_1RC0RA_0LD---_0RF0LE_0LG1LF_1LA0RE_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16572_07 : ~halts (TM_from_str "1RB1LG_1RC0RA_0LD---_0RF0LE_0RA1LF_1LA0RE_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=000100 d1=010100 d1a=01 *)
Lemma sbc7_16572_08 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD---_1LE1LB_1RE0LF_1LG0LE_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD---_1RE1RB_1LE0RF_1RG0RE_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [1;0] [0] [0;0;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [0;1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01010 d1=01110 d1a=- *)
Lemma sbc7_16572_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0RF_1LE0RA_0LF---_0RA0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;1;0;1;0] [0;1;1;1;0] [0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10100 d1=11100 d1a=- *)
Lemma sbc7_16572_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0RF_1LE0RA_0LF---_1LC0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;0] [0] [1;0;1;0;0] [1;1;1;0;0] [1;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16572_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LD_0LE1RE_0RA1LF_---0LA_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16572_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_0LA0LE_1LC0RA_0LD0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RF_0RA0RE_1RC0LA_0RD0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16572_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_0LA0LE_1LC0RA_0LD0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RF_0RA0RE_1RC0LA_0RD0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16572_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_0LE0RE_0RA1LF_0LA---_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
