(* SBC7_14460.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14460) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14460_00 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RF_1LA0LB_0LF0RE_0RA0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14460_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_0LA0LE_1LC0LF_0RC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_0RA0RE_1RC0RF_0LC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_14460_02 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_0LA1LE_1LC0LF_0RC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_0RA1RE_1RC0RF_0LC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14460_03 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LE_---1LE_1RD0LF_1LA0RA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RE_---1RE_1LD0RF_1RA0LA_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14460_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LF_0LF0LB_0LC---_0LA0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RF_0RF0RB_0RC---_0RA0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14460_05 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LA_0LE---_0RA1RF_0LC0RB_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14460_06 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LF_1LB---_1RA0LC_0LG0RA_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14460_07 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14460_08 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LA_0LE0RB_1LB---_0RD0RE_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14460_09 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LA_1LE0RB_1RF---_0RA0LC_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14460_10 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_0RA0LE_1LA0RF_1RG1RD_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14460_11 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RB_1LE0LC_0RB1LA_0LD0RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14460_12 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RB_1LE0LC_0RB1LA_1LD0RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14460_13 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RB_1LE0LC_0RB1LA_1LD0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14460_14 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RE_1LA0LE_0RA0LC_0LE0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
