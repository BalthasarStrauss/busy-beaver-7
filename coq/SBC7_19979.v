(* SBC7_19979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19979_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0LC_1RE0LC_1RF0RA_1RA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19979_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_0LC1LA_1LA0LA_0RA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_0RC1RA_1RA0RA_0LA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19979_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_1LB1LF_1LA1RE_1LC1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_1RB1RF_1RA1LE_1RC1LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19979_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE0LD_1LE---_1RB1RA_1LC0RA_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE0RD_1RE---_1LB1LA_1RC0LA_1LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19979_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LF1LD_1LE---_1RB0LB_1RB0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1RF1RD_1RE---_1LB0RB_1LB0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19979_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RA1LD_1LE---_1RB0LB_1RB0RA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_1LA1RD_1RE---_1LB0RB_1LB0LA_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_---1LC_1RA0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_---1LC_1RA0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_---1LC_1RA1RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_---1LC_1RA1RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_0LB1LC_1RA0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_0LC1LC_1RA0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_0LC1LC_1RA1RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_0RC1LC_1RA1LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19979_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RA_1LC1LC_1RA0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
