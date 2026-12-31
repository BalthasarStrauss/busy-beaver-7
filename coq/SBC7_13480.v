(* SBC7_13480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13480_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RD_0RE0LC_0RG0LB_0RG---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13480_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RE_0RE0LG_1LB1LB_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LE_0LE0RG_1RB1RB_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13480_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RE_0RE0LG_1LC1LB_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LE_0LE0RG_1RC1RB_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13480_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RF_0RE0LG_1LC1LB_0LE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LF_0LE0RG_1RC1RB_0RE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13480_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LA_1LE1LB_1RF1LE_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13480_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LC_0LE0RA_1RA1LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13480_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_0LC1LB_0RG1RD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_0RC1RB_0LG1LD_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13480_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_0LC1LB_0RG1RD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_0RC1RB_0LG1LD_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13480_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LF_1LE0RF_1LG0LB_0RD1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RF_1RE0LF_1RG0RB_0LD1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13480_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LC_1RE1LA_1RA1RF_0RE1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13480_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LE_0LC0LC_1LA0LG_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RE_0RC0RC_1RA0RG_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13480_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LE_0LC0LC_1LA0LG_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RE_0RC0RC_1RA0RG_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13480_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LE_0LC0RG_1LA0LG_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RE_0RC0LG_1RA0RG_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13480_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LE_0LC0RG_1LA0LG_1RB0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RE_0RC0LG_1RA0RG_1LB0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13480_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE0LF_0LF0LA_0RA0RA_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE0RF_0RF0RA_0LA0LA_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
