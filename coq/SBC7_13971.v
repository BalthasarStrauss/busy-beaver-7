(* SBC7_13971.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13971) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA0RG_0RF1RD_1LD0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_01 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA1RF_0RC1RD_0RG0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LA1RG_0RC1RD_---0RD_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0LE0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_04 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0RE0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_13971_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE1LB_1RB1LD_0RC1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B C [1] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13971_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0LE1LB_1RF1LD_0RC1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_07 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC1LD_---0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_08 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0LA_1RC1LG_---0RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_09 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RA0RB_1RF1LD_1LG0RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13971_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RA_0RE0RG_0RC1LF_0LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13971_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA0LB_1LB---_0LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA0RB_1RB---_0RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13971_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA0LB_1LB---_0LG0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA0RB_1RB---_0RG0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13971_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA0LB_1LB---_0LG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA0RB_1RB---_0RG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13971_14 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1RD_0RA0LB_1LB---_0LG0LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD1LD_0LA0RB_1RB---_0RG0RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
