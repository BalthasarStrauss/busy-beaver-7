(* SBC7_9847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9847_00 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1LA_0LE1RF_1RB1LC_0LG0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD1RA_0RE1LF_1LB1RC_0RG0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_01 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RA_0LE1LB_1RB1LD_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_02 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RA_0LE1RA_1RB1LD_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9847_03 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RA_0LE1RA_1RB1RC_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RA_1RE0LA_---1LD_0RE0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9847_05 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RE_0LE---_1RB1RF_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_06 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RE_0LE1RA_1RB1LD_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9847_07 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RE_0LE1RA_1RB1RC_---0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_9847_08 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RG_1LE---_0LA0RB_0LD0RA_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD1LG_1RE---_0RA0LB_0RD0LA_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9847_09 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RG_1LE---_0LA0RB_0LD0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD1LG_1RE---_0RA0LB_0RD0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9847_10 : ~halts (TM_from_str "1RB1LF_0RC0LF_1LD1RG_1LE---_0LA0RB_0LD0RA_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RF_1RD1LG_1RE---_0RA0LB_0RD0LA_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_11 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1LD_0RE---_1LF1RA_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_12 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_0RE---_1LF1LB_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_13 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_0RE---_1LF1RA_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9847_14 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1RA_0RE0LA_0LF---_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
