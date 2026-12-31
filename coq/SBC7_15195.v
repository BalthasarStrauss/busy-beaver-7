(* SBC7_15195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15195_00 : ~halts (TM_from_str "1RB0RG_1LC1LG_0LD1LC_1RD1RE_1RF0RA_---0LA_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15195_01 : ~halts (TM_from_str "1RB0RG_1LC1LG_0LD1LC_1RD1RE_1RF0RA_---0LC_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15195_02 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RB_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LB_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15195_03 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RA0LD_1LE1LC_1RF1RC_---1RA_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15195_04 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RA0LD_1LE1LC_1RF1RC_---1RA_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15195_05 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RF0LD_1RE1LD_1RF1LC_---1RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15195_06 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RD0LC_0RE1RA_0LB1RF_1LD---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15195_07 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RD0LC_0RE1RA_0LG1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15195_08 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RD0LC_0RE1RA_0LG1RF_1LD---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15195_09 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RE0LD_0LB0RA_0RA1RF_1LA---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15195_10 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RE0LD_0LB1RF_0RA1RF_1LA---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15195_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0RD_1RA0LC_1RF0RB_0LF1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0LD_1LA0RC_1LF0LB_0RF1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=0 d0=101 d1=111 d1a=- *)
Lemma sbc7_15195_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0LE1LD_1RF1RA_0RE---_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat D G A [1] [0] [1] [0] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15195_13 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RA1LD_0LE0LC_0LF0LG_0RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LA1RD_0RE0RC_0RF0RG_0LB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15195_14 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LB_0LA0RE_0RF1LG_---1LB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
