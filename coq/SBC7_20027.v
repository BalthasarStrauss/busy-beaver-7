(* SBC7_20027.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20027) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=1 *)
Lemma sbc7_20027_00 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LE0LD_0LE0RA_1LF0LB_1RA---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20027_01 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RE_1RA0LE_0RG0LF_1LD0LG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20027_02 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RE_1RA0LE_0RG0LF_1LD1RC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20027_03 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RE_1RA0LE_0RG0LF_1LD1RF_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20027_04 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RF_0RA0LE_1LF0RB_0RG0LE_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_20027_05 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_0LF0LE_1LC0LD_0RB0RF_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LG_0RF0RE_1RC0RD_0LB0LF_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20027_06 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0LG_0RE0RF_1LF1RC_0LC---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20027_07 : ~halts (TM_from_str "1RB1RA_1RC0LA_0RD0RE_1LE1RF_0LF---_1RC0LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20027_08 : ~halts (TM_from_str "1RB1RA_1RC0LB_1LD1RF_1LB1RE_0LG0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20027_09 : ~halts (TM_from_str "1RB1RA_1RC0LB_1LD1RF_1LB1RE_0RC0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20027_10 : ~halts (TM_from_str "1RB1RA_1RC0LC_0LD0RF_1LE1RD_1RA0LF_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_20027_11 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LC0LB_1LG1RF_0LG---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1RC0RB_1RG1LF_0RG---_1LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_20027_12 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1LE0LB_1LC---_1LG0RG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LF_1RE0RB_1RC---_1RG0LG_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_20027_13 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RF_1LE0LB_1LC---_1LG0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LF_1RE0RB_1RC---_1RG0LG_1LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_20027_14 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1RE_1LC0LB_1LA0LF_0RG0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB1LE_1RC0RB_1RA0RF_0LG0LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.
