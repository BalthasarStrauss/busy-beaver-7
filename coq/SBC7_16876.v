(* SBC7_16876.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16876) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16876_00 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_0RG0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16876_01 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_1RG0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16876_02 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_1RG0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16876_03 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_1RG0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16876_04 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1RE1RF_0RC0RD_1RG0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16876_05 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RF1LA_0LE1LE_0LF0LD_0LG0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1LF1RA_0RE1RE_0RF0RD_0RG0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16876_06 : ~halts (TM_from_str "1RB1RD_1LC1RC_---1LA_0RF0LE_0RA1LF_0LG0RE_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16876_07 : ~halts (TM_from_str "1RB1RD_1LC1RC_0LA0LD_0LE1LC_1RE1RF_0RG---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16876_08 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LF1RD_0RG0RE_1LC---_1LD1LG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16876_09 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LC1LD_0RE1RG_1RC0LF_1LE0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16876_10 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LD0LD_0LE0LA_1RF1RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16876_11 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LD1RC_0LE0LA_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16876_12 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RA0LD_1LA1LG_0LF0LA_0LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_0LA0RD_1RA1RG_0RF0RA_0RC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16876_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RA0LD_1LA1LG_0LF1LA_0LC0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_0LA0RD_1RA1RG_0RF1RA_0RC0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16876_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RA0LD_1LA1LG_0LF1LA_0LC0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_0LA0RD_1RA1RG_0RF1RA_0RC0LF_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
