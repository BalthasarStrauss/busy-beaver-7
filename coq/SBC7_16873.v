(* SBC7_16873.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16873) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16873_00 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1RE---_1RF0LF_0RC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_16873_01 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE1RD_0LB0RB_---1LF_1LG0LD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_16873_02 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE1RD_0LB0RB_---1LF_1LG0LD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_16873_03 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE1RD_0LB0RB_---1LF_1RG0LD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_16873_04 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE1RD_1RB0RB_---1LF_1LG0LD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_16873_05 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE1RD_1RB0RB_---1LF_1RG0LD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16873_06 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD1LA_0LF0LE_1LD0RB_1LG0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD1RA_0RF0RE_1RD0LB_1RG0LG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16873_07 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RE0RA_1LE0RE_0RB0LF_0LG---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16873_08 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LB0RA_1LE1RF_1LA0LD_0RG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16873_09 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LE0RA_1LE1RF_1LA0LD_0RG---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16873_10 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LE0RA_1LE1RF_1LA0LD_0RG---_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16873_11 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LE1RD_0LE0RB_---1LF_0LA0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RE1LD_0RE0LB_---1RF_0RA0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010101 d1=001101 d1a=- *)
Lemma sbc7_16873_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LG0LD_1LE0RG_0LF0LF_0LB1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RG0RD_1RE0LG_0RF0RF_0RB1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1;0;0] [1] [0;1;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16873_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1LA1RE_0RC0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16873_14 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LB_1LA1RE_0RC0RF_1RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
