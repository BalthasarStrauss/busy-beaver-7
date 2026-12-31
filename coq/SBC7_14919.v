(* SBC7_14919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14919_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_1RE1LD_0RF1RA_1RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14919_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB---_0RG1RE_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14919_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB---_1RG0RA_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14919_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0LC_1RB0RA_1RG---_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14919_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RE0LC_1RB0RA_1RG---_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14919_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0RD_0LF1LE_0LB---_1RG0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0LD_0RF1RE_0RB---_1LG0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14919_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0RD_0LF1LE_0LB1RG_1RD0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0LD_0RF1RE_0RB1LG_1LD0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14919_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE1LD_0RA0RC_1LA0LB_1RD0RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_14919_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_0LB1LG_0RA---_1RC0LB_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14919_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_0RB0LF_0LA1RD_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14919_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LD_1RB---_0RG1RE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14919_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1RB_0LC---_1RB1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14919_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1RD_0LC---_1RB1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14919_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC1RG_1RB---_0RG0LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14919_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA1LD_0LB0LG_1RB---_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA1RD_0RB0RG_1LB---_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
