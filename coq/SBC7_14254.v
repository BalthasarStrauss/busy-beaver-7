(* SBC7_14254.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14254) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14254_00 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RE0LD_1LE1RD_1RF0RA_1LG1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14254_01 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RE0LD_1RC1LE_0LA0RF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0LE0RD_1LC1RE_0RA0LF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14254_02 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RF0RD_0LA1RE_1LA0RE_1RG0LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14254_03 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LE0LD_1LA0RB_---0RF_0LG1RB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_1RE0RD_1RA0LB_---0LF_0RG1LB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14254_04 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LE0LD_1LA0RB_---1RA_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_1RE0RD_1RA0LB_---1LA_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14254_05 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LE0LD_1LA0RB_---1RA_0LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_1RE0RD_1RA0LB_---1LA_0RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14254_06 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LE0RD_---1LB_0LF0LB_1RG0RF_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_1RE0LD_---1RB_0RF0RB_1LG0LF_0RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14254_07 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LE0RD_---1LB_0LF0LB_1RG0RF_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_1RE0LD_---1RB_0RF0RB_1LG0LF_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14254_08 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RE0RD_---1RE_0RB1RF_1LA1RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14254_09 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RE0RD_---1RE_0RB1RF_1LA1RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_14254_10 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RF1LD_0LE1RD_1LC0LG_0RA0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14254_11 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RG0LD_0RE0RD_0RF---_0LC1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_1LG0RD_0LE0LD_0LF---_0RC1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14254_12 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LA1LD_1RE0RG_0RB0LB_---0LG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14254_13 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LD0LD_1RE0LA_0LE1RF_0RB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14254_14 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LD0LD_1RE0LA_0LF0RF_0RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
