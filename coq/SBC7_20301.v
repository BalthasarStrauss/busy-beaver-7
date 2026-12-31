(* SBC7_20301.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20301) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_00 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0LB_0LA0RG_0LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_01 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0LB_0LA0RG_0LD---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_02 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0LB_0LA1LA_0LD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20301_03 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0LB_0LA1LG_0LD0RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_04 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0LG_0LA0RD_0LG---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_05 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0RB_0LA0RD_0LG---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_06 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0RF_0LA0RD_0LG---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_07 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0RG_0LA0RD_0LF0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_08 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0RG_0LA0RD_0LF0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_09 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0RG_0LA0RD_0LG---_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20301_10 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RA_0RB0RG_0LA0RD_0LG---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20301_11 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD0LB_1LB1LA_0LB1LG_---1RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD0RB_1RB1RA_0RB1RG_---1LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20301_12 : ~halts (TM_from_str "1RB1RF_0RC1LG_0LD---_1LE0LG_1RA0LD_0RG0LG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20301_13 : ~halts (TM_from_str "1RB1RF_0RC1LG_0LD---_1LE0LG_1RA0LD_0RG1RC_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20301_14 : ~halts (TM_from_str "1RB1RF_0RC1LG_0RD0RB_1RE1RA_0LA0RG_0LB---_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
