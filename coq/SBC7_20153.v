(* SBC7_20153.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20153) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_00 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LD0RA_0LE0RB_1LG0LF_0LB---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_01 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LD1RE_0LE0RG_1RF0LF_0RC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20153_02 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA0LD_0LE0RA_1LG0LF_0RD---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RD_1RA0RD_0RE0LA_1RG0RF_0LD---_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20153_03 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA0LD_0LE0RA_1LG0LF_1LG---_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RD_1RA0RD_0RE0LA_1RG0RF_1RG---_1LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_04 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_05 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD0RA_0LE1RG_1LG0LF_0LB---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_06 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1LE_0LE0RG_0RF0LB_0LA1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20153_07 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1LF_0LE0RF_1RF0LB_0RG0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20153_08 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1LF_0LE0RG_1RF0LB_0RF1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_09 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RF_1RB1RF_0LG0RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_10 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RG_1RB0LF_0RC0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_11 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RG_1RB0LF_0RC0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_12 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RG_1RB1RF_0LF0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_13 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RG_1RF0LF_0RC0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20153_14 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RA_0LE0RG_1RF0LF_0RC0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
