(* SBC7_18918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18918_00 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RB1RD_---1LE_1LF0LE_1RB1RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18918_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RB1RD_---1LE_1LF0LE_1RB1RD_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18918_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_0RB1RD_---1LE_1RF0LE_0LD0RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18918_03 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_1LC0LB_1LF---_1RB0RF_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18918_04 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_1LC0LD_1LF---_1RB0RF_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18918_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_0LE0LB_1LF0LB_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18918_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_0LE1RD_1LF0LB_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18918_07 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD0LD_0LE0RF_0RC0LB_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18918_08 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD0LD_0LE0RF_1LC0LB_0RA---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18918_09 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD0LD_0LE0RF_1LC0LE_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18918_10 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD0LD_0LE0RF_1LC0LE_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100100 d1=101001 d1a=101 *)
Lemma sbc7_18918_11 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0LB_1LC1LA_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G G [0] [0] [1;0;1] [0] [1;0;0;1;0;0] [1;0;1;0;0;1] [1;1;0;1;0;0] [1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100100 d1=101001 d1a=101 *)
Lemma sbc7_18918_12 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0LE_1LC1LA_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G G [0] [0] [1;0;1] [0] [1;0;0;1;0;0] [1;0;1;0;0;1] [1;1;0;1;0;0] [1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18918_13 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1LE0RF_0RF1LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1RE0LF_0LF1RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18918_14 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1LE0RF_1RD1LG_1RD1LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1RE0LF_1LD1RG_1LD1RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
