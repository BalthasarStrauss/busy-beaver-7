(* SBC7_14800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14800_00 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA---_0LF0LE_1LD0RE_1LA0RA_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA---_0RF0RE_1RD0LE_1RA0LA_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A D [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14800_01 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA0RA_---0LE_1LF0RE_0LC0LE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA0LA_---0RE_1RF0LE_0RC0RE_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A F [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14800_02 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA0RA_---0LE_1LF0RE_0LC0LE_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA0LA_---0RE_1RF0LE_0RC0RE_1LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A F [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14800_03 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD---_0LF0LE_1LD0RC_1LA0RA_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD---_0RF0RE_1RD0LC_1RA0LA_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D A [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14800_04 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD---_0LF0LE_1LD0RE_1LA0RA_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD---_0RF0RE_1RD0LE_1RA0LA_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D A [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14800_05 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LA_1RE0LE_0RF0LB_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14800_06 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LF_0RB1LE_0LC1RC_---1LA_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14800_07 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LF_0RB1LE_0LC1RC_---1LA_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14800_08 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LF_0RB1LE_0LC1RC_---1LA_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14800_09 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RE_0LF0LC_1LD---_1LA0RA_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LE_0RF0RC_1RD---_1RA0LA_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D A [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14800_10 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LF_1LE1RB_---0RF_0LB1LF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14800_11 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LG_0LE---_1RA0LF_1LG1LE_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14800_12 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RC_0LE---_1RA0LF_1LG1LE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14800_13 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RE_0LE1RB_1RA0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14800_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RE_1LC1RB_1RA0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
