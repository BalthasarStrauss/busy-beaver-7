(* SBC7_2675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_2675_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE1LG_1RD1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE1RG_1LD1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2675_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1LE_1LE---_0RE1RF_0RA0LB_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1RE_1RE---_0LE1LF_0LA0RB_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE0LB_0LB1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_03 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE0LB_1LD1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_04 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE0LB_1LF0LD_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_05 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE0LB_1LF1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_06 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE0LD_0LB1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE0LD_1LD1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_08 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1LD_1LF0LD_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_09 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1LF_0LB1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_10 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1LF_1LD1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_11 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1LF_1LF0LD_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_12 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1LF_1LF1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_13 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1RF_0LB1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2675_14 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RA_0RE1RF_1LD1LF_0LA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
