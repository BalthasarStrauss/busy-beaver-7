(* SBC7_14964.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14964) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14964_00 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RD1RD_0RE0RC_1LF1RA_0LG---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14964_01 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RE0RD_1RE0LF_1LD0RA_0LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_0LE0LD_1LE0RF_1RD0LA_0RG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010010 d1a=- *)
Lemma sbc7_14964_02 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RF0RD_1LE1RG_0LB1LF_1RA0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14964_03 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RF1RD_1RE1LD_1LB0RB_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14964_04 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RF1RD_1RE1LD_1LB0RB_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14964_05 : ~halts (TM_from_str "1RB0RF_0LC0LD_1RG1LD_1LE1LF_0RD0LB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RD_1LG1RD_1RE1RF_0LD0RB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14964_06 : ~halts (TM_from_str "1RB0RF_0LC0LE_0RD1RC_1LE1RA_0LA0RG_0LD---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14964_07 : ~halts (TM_from_str "1RB0RF_0LC0LE_1RD0LC_1LE1RG_1LC1RF_0LF0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14964_08 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LA1RD_0RE0LD_1LC1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_14964_09 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LD1LB_1RE0LA_1LB---_1RG1LC_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_0RD1RB_1LE0RA_1RB---_1LG1RC_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B C [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14964_10 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LE0RD_1LC0RA_1RA0LA_0LD0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14964_11 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LA1LD_1RE1LA_1LG1RC_---0LG_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RF_1RA1RD_1LE1RA_1RG1LC_---0RG_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14964_12 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0RD_0RE---_1LC0RC_1LG0RC_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14964_13 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0RD_1RE---_0RF1LA_1LG0RC_0LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14964_14 : ~halts (TM_from_str "1RB0RF_0LC0LF_1RA0RD_1RE---_0RF1LA_1LG0RC_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.
