(* SBC7_17100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_00 : ~halts (TM_from_str "1RB1RE_1RC0LE_0RD1LB_1LB---_1RF0LC_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_01 : ~halts (TM_from_str "1RB1RE_1RC0LE_0RD1LB_1LB0RF_1RF0LC_0RA1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_02 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD---_0LE1RB_1RG0RF_0LC0RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_03 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD---_1RF1RB_0RG1LD_0RA1LB_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001100 d1a=- *)
Lemma sbc7_17100_04 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD0RA_1LB1LD_1RF0LC_1RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD0LA_1RB1RD_1LF0RC_1LG---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D B [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17100_05 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD0RE_---0LA_0LF1RB_1LC1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD0LE_---0RA_0RF1LB_1RC1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17100_06 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD0RE_---0LA_0LF1RB_1LC1LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD0LE_---0RA_0RF1LB_1RC1RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17100_07 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD0RF_0LA0LA_0LB1LC_1LA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD0LF_0RA0RA_0RB1RC_1RA1LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17100_08 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1RF_---0LA_0LC1RB_0LF1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1LF_---0RA_0RC1LB_0RF1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17100_09 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1RG_0RB0RA_1LF0RB_1LA1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_10 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB---_1RF0RD_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_11 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB---_1RF0RD_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_12 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB---_1RF0RD_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_13 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RA_0RF0RD_1LC0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17100_14 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RA_0RF0RD_1LC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
