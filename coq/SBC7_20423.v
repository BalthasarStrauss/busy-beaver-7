(* SBC7_20423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20423_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_0RD0LE_1LE0RE_0LB1LF_0RA---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_0LD0RE_1RE0LE_0RB1RF_0LA---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20423_01 : ~halts (TM_from_str "1RB1RG_1RC1LD_0RD0LG_1LE1LF_0LB0RC_0LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_0LD0RG_1RE1RF_0RB0LC_0RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20423_02 : ~halts (TM_from_str "1RB1RG_1RC1LD_0RD1LA_1LE0RE_0LB0LF_0RB---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_0LD1RA_1RE0LE_0RB0RF_0LB---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20423_03 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD1RE_0LA0LB_1RF1RG_0RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20423_04 : ~halts (TM_from_str "1RB1RG_1RC1LE_0LC0RD_1RE1LE_0LF0RA_1LD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_0RC0LD_1LE1RE_0RF0LA_1RD0RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20423_05 : ~halts (TM_from_str "1RB1RG_1RC1LE_0LD0LD_---0LB_1LF0LD_1RA0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20423_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_0LD0LF_---0LB_1LF0LD_1RA0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20423_07 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD---_0LE1RD_0LB1RF_0RA1LF_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20423_08 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD---_1LE1LF_0LB0LC_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20423_09 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD0RC_1RE0LF_0LB1RF_0RA1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20423_10 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LE_0RF0RE_0RF1RD_1LG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20423_11 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LE_1RA0RB_0LF0RD_1RB0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20423_12 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20423_13 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_1LE0LD_0LA0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LA_1RE0RD_0RA0RF_1RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20423_14 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
