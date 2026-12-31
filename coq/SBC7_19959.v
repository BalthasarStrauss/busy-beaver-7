(* SBC7_19959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19959_00 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LD1RE_0LE0RB_0RF0LB_0LA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19959_01 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LD1RF_0LE0RA_0LF0LF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19959_02 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LD1RF_0LE0RA_1RD0LF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19959_03 : ~halts (TM_from_str "1RB1LG_0RC1LD_1RD0LF_1LE0RG_---1LF_1LG0LA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1LD0RF_1RE0LG_---1RF_1RG0RA_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19959_04 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD0RG_0RE0LE_1LF0RG_0LA---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD0LG_0LE0RE_1RF0LG_0RA---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19959_05 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1LD_0RE0LE_1LF0RG_0LA---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1RD_0LE0RE_1RF0LG_0RA---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19959_06 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RA_1RE0RB_1LF0RD_---0LA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19959_07 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RE_1LB0LB_0LF0LA_0RA1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LE_1RB0RB_0RF0RA_0LA1LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19959_08 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB---_0LF1RA_0RA0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB---_0RF1LA_0LA0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19959_09 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0LB_0LF1RA_0RA1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0RB_0RF1LA_0LA1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19959_10 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB0RA_0LF1RA_1RC0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB0LA_0RF1LA_1LC0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19959_11 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB1LE_0LF1RA_0RA0LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB1RE_0RF1LA_0LA0RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19959_12 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB1LF_0RD0LA_0RA0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB1RF_0LD0RA_0LA0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19959_13 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1RC1LB_0LF1RA_0RA0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1LC1RB_0RF1LA_0LA0RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19959_14 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD0LB_1LB0LF_0LB1LF_0LC1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD0RB_1RB0RF_0RB1RF_0RC1LA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.
