(* SBC7_19367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19367_00 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE0LG_1RB0LF_1RE1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE0RG_1LB0RF_1LE1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19367_01 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1RA_0LA---_0RC1LF_1LG0LC_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19367_02 : ~halts (TM_from_str "1RB1LB_0RC0RE_1RD0LA_1LB0RB_0LF1LE_1LG---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19367_03 : ~halts (TM_from_str "1RB1LB_0RC0RE_1RD0LA_1LB0RB_0LF1LE_1LG---_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19367_04 : ~halts (TM_from_str "1RB1LB_0RC0RF_0LD0LE_1LC0RD_1LA---_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19367_05 : ~halts (TM_from_str "1RB1LB_0RC0RF_0LD0LE_1LC0RD_1LA---_1RG0LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19367_06 : ~halts (TM_from_str "1RB1LB_0RC0RF_0RD1RC_1LE0LA_1LA0LF_0RF1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_0LD1LC_1RE0RA_1RA0RF_0LF1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19367_07 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RA_0LE---_1LF1LB_0RC0LG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19367_08 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RE_0LE1RA_1RB0LB_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19367_09 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RG_0LE---_1LB1LA_0LA0LC_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19367_10 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RG_0LE---_1LB1LA_0LA0LC_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19367_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RG_0LE---_1LB1LA_0LA0LC_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19367_12 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LD_1LC1LE_---1LA_1RB1RG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [1] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19367_13 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LD_1LE---_1LA0LD_1RB1RG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [1] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19367_14 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_1LA0LE_1LD---_1RB1RG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [1] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
