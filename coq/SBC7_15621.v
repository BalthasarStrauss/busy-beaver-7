(* SBC7_15621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB0RA_0RF0RB_1RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LB_1RB0RA_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15621_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LF_0LB0LC_1LF1LG_---0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RF_0RB0RC_1RF1RG_---0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15621_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LF_0LB0RE_1LF1LG_---0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RF_0RB0LE_1RF1RG_---0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LF_1RB0RA_1RA0RB_---1RG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_15621_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LG_0RE1LF_1RA0LF_0LB0RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15621_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15621_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RA_0LB0LF_0LC1RE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LA_0RB0RF_0RC1LE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RA_0RF0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RA_0RF0RB_0RG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15621_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RA_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RA_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RA_0RF0RB_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RA_1RA0RB_0LG0LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15621_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RF_1RB0RA_1RA0RB_1LG0LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
