(* SBC7_15659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15659_00 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD1RF_0RE0LF_1LC0RG_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15659_01 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LF_1LF1LE_0LC0LD_0RF1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RF_1RF1RE_0RC0RD_0LF1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15659_02 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LG_1LF1LE_0RA0LD_1LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RG_1RF1RE_0LA0RD_1RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15659_03 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1LA_---1LE_1RF0LF_0LB1RB_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1RA_---1RE_1LF0RF_0RB1LB_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15659_04 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_0LC---_1RF1LE_0LB1RA_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15659_05 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_0LC0LB_1RF1LE_---1RA_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15659_06 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_0LC1RB_1RF1LE_---1RA_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15659_07 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LF_0LE1RA_---0LF_0RA1LF_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15659_08 : ~halts (TM_from_str "1RB1LC_1RC1LA_0LD1RF_0RB1LE_0LG0RC_0RE0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15659_09 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD1LE_1LB1RE_0RF0LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15659_10 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD1LE_1LD1RE_0RF0LB_0RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15659_11 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0LG_0LF0RE_---0RC_0LA0LD_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RB_1RD0RG_0RF0LE_---0LC_0RA0RD_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15659_12 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0LG_0LF0RE_---0RC_0LA0LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RB_1RD0RG_0RF0LE_---0LC_0RA0RD_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15659_13 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD1RF_0LA0LE_1RA1LC_---0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15659_14 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD1RF_0LE0LE_1RA1LC_---0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
