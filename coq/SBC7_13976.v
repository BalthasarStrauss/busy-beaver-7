(* SBC7_13976.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13976) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13976_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_1LA---_0RF1LD_1RA0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13976_01 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RA_1LC1LE_0RC1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13976_02 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RC_0LA1LB_1LF0RA_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LC_0RA1RB_1RF0LA_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13976_03 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RC_0LA1LB_1LF0RA_0RB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LC_0RA1RB_1RF0LA_0LB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13976_04 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RC_0LA1LD_1LF0RA_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD1LC_0RA1RD_1RF0LA_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13976_05 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0LA---_0RF1RD_1LD1RA_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13976_06 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0LA0RB_0RF0LB_1LD1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13976_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD1RE_0LA0RB_0RF1RD_1LD1RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_13976_08 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_0LA---_0LB1LG_1RA1RD_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_13976_09 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_0LA---_0LB1LG_1RE1RD_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B E [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13976_10 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_0LA1RF_0RC1RD_---0RG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13976_11 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA---_0RC0LE_0RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13976_12 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA---_0RC1RD_0RG1LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13976_13 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA---_0RC1RD_1LC0RG_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13976_14 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RF_0LA0RB_0RC0LB_0RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
