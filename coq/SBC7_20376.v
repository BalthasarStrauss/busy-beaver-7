(* SBC7_20376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20376_00 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0LB_0LB---_1LF0LC_1RA0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20376_01 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0LB_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20376_02 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0LD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20376_03 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RB_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20376_04 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RC_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20376_05 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20376_06 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD0RE_1LE---_1RA0LF_0LB1RD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20376_07 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1LG_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20376_08 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RC_1LE1RF_1RD0LA_0RG---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20376_09 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LB---_0LF0LG_0RA0LB_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RE_0RD1LF_1RB---_0RF0RG_0LA0RB_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20376_10 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LB0LA_0LF1LF_0RA0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RE_0RD1LF_1RB0RA_0RF1RF_0LA0RB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20376_11 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LB1LA_0LF0LA_0LD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RE_0RD1LF_1RB1RA_0RF0RA_0RD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20376_12 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LE---_0LA0RB_0RE1LA_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20376_13 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LE1RD_1RC0LA_0RG---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20376_14 : ~halts (TM_from_str "1RB1RG_0RC1LE_0LD1RF_1LE1RF_1RD0LA_0RG---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
