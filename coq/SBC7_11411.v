(* SBC7_11411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11411_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1LA_1LF0RE_1RC0RE_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB1RA_1RF0LE_1LC0LE_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11411_01 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RA_1RC1RE_0RG1LF_1LD0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11411_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RD_0RF0LE_0LC0LD_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11411_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11411_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11411_05 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11411_06 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RD_0RF0LE_0LC0LE_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11411_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RD_0RF0LE_0LC0LE_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11411_08 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0RD_0RF0LE_0LC0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11411_09 : ~halts (TM_from_str "1RB1RD_1RC0LD_1RD0RD_0RE1LG_1RF0RB_0LG---_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1001 d1a=1001 *)
Lemma sbc7_11411_10 : ~halts (TM_from_str "1RB1RD_1RC0LD_1RD0RF_1LE0RB_1LB0LE_1RA0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RD_1LD0LF_1RE0LB_1RB0RE_1LA0LG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] [1;0;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_11411_11 : ~halts (TM_from_str "1RB1RD_1RC0LD_1RD0RF_1LE0RB_1LB0LE_1RA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RD_1LD0LF_1RE0LB_1RB0RE_1LA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11411_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_1RD0RG_1LE0RB_1LA0LF_1RB1LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11411_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_1RD0RG_1LE0RB_1RF0LE_1LD1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11411_14 : ~halts (TM_from_str "1RB1RD_1RC0LD_1RD0RG_1LE1LE_1RF1LA_---0RB_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
