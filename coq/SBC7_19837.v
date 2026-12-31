(* SBC7_19837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19837_00 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD---_0LG0RE_0RF0LD_1LD1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD---_0RG0LE_0LF0RD_1RD1RA_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19837_01 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD---_0LG0RE_1RF0LD_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD---_0RG0LE_1LF0RD_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19837_02 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD---_0LG0RE_1RF0LD_1LG1RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD---_0RG0LE_1LF0RD_1RG1LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19837_03 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RG_1LA0RA_0LF---_0LC0RF_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19837_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RG_1LA0RA_0LF---_0LC1LD_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19837_05 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD1RF_1LA---_1LA1LF_0LD0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G B [1] [0] [0;1;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19837_06 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_0LF0LE_0LG0LC_1RF0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_07 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_0LA0LF_0RG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_0RA0RF_0LG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_08 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_09 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0LA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0RA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_10 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0LA0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0RA0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_11 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0RG0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0LG0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_12 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_0RG0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_0LG0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_13 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1LA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1RA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19837_14 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1LA0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1RA0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
