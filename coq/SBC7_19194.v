(* SBC7_19194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19194_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1LF1LE_1RA1RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19194_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1LF1RB_1LC1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_19194_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LC1RE_1RF0RB_1LC1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19194_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0LB_1LF0LD_1RA---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_0RF0LD_1LC1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_1LC0LF_1LE---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_1LC0LF_1LE---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_1LC0LF_1LE0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_1LF0LD_1RD0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RB_1LF0LD_1RD1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19194_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RD_1LF0LD_1RA1LE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0RF_1LC0LD_0RC0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19194_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE1LF_1LC0LD_---1RG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19194_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1RE0LF_0LD1RA_1LD1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_19194_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1RE0RA_0LF---_1LC1LF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0RD_1LE0LA_0RF---_1RC1RF_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
