(* SBC7_14330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14330_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RE0RD_1RC0RE_1RF0LA_0LE---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14330_01 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RG0RD_1LE1RF_0LF0RC_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14330_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_---0LD_1LA0RE_1RF1RC_0RA0RE_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14330_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_---0LD_1LA0RE_1RF1RC_0RA0RE_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14330_04 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LA1RD_0LB0RA_0RF---_1LC1RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14330_05 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LA1RD_1LB---_1RF0RE_1LA0LC_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_0RA1LD_1RB---_1LF0LE_1RA0RC_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14330_06 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LD0LD_1LA1LA_0RF---_0RG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_0RD0RD_1RA1RA_0LF---_0LG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14330_07 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LD0LD_1LA1LA_0RF---_1RG0RA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_0RD0RD_1RA1RA_0LF---_1LG0LA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14330_08 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RA1RD_0LB0RE_1RF---_1LA0RB_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14330_09 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_0RB0LA_1RF---_1LD1RB_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [0;1] [1] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14330_10 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0LE0RF_1LC0LB_1RC1RF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1RD_0RE0LF_1RC0RB_1LC1LF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14330_11 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0RB1LA_0RF---_1LG0RD_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14330_12 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_1LA---_1LF0RD_0RA0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14330_13 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_1LB1RF_0LC0LE_0RD0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1RD_1RB1LF_0RC0RE_0LD0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14330_14 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_1LB1RF_0LC0LE_0RD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1RD_1RB1LF_0RC0RE_0LD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
