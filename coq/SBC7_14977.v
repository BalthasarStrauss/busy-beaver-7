(* SBC7_14977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14977_00 : ~halts (TM_from_str "1RB0RF_0LC1LC_0RE0LD_1RC1LE_1LA0RA_1RB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RC_0LE0RD_1LC1RE_1RA0LA_1LB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14977_01 : ~halts (TM_from_str "1RB0RF_0LC1LC_0RF0LD_0LE---_1RC1LB_1LD1RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RC_0LF0RD_0RE---_1LC1RB_1RD1LG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14977_02 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RC_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14977_03 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LG1LA_1RE1RD_1LC0RG_---0LE_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14977_04 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RC1RD_0LE1RG_0LC0RF_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14977_05 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_14977_06 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE0RG_1LB1RA_1LC---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14977_07 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1RG_0LA1RA_1LB---_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14977_08 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1RG_0LA1RA_1LG---_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14977_09 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1RG_0LE1RA_1LB---_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14977_10 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1RG_0LE1RA_1LG---_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14977_11 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RD1LB_0RE1RG_0LF1RA_1LB---_0LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14977_12 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14977_13 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14977_14 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
