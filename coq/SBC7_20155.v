(* SBC7_20155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_00 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE---_1RB0LF_0RC0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_01 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE---_1RB0LF_0RC0RG_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_02 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE---_1RF0LF_0RC0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_03 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE---_1RF0LF_0RC0RG_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20155_04 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RG_0RF0LB_0LA1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20155_05 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0LA1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_06 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RG_1RB1LD_0RC0RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_07 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RG_1RB1LD_0RF0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_08 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RG_1RF1LD_0RC0RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_09 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE1RG_1RB1LD_0RC0RF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20155_10 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE1RG_1RB1LD_0RF0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_11 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE1RG_1RF1LD_0RC0RF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20155_12 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RE_0LE0RG_1RB0LB_0LA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20155_13 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD0RG_0LE0LB_1LF1LC_0LA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RG_1RD0LG_0RE0RB_1RF1RC_0RA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20155_14 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_0RF0LB_1LA0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
