(* SBC7_15801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_0RE0RB_1RC0LF_1LC---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RG_0LE0LB_1LC0RF_1RC---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_0RE1LC_0LD0LF_1RE---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RG_0LE1RC_0RD0RF_1LE---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1RE1RE_0LF0LD_---1LC_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RG_1LE1LE_0RF0RD_---1RC_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15801_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC0RB_1RF0LD_1RG0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RC0LB_1LF0RD_1LG0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15801_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC0RB_1RF0LD_1RG0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RC0LB_1LF0RD_1LG0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15801_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC0RD_1RF0LD_0RG0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RC0LD_1LF0RD_0LG0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15801_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC0RD_1RF0LD_1RG0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RC0LD_1LF0RD_1LG0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15801_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LC1RC_1RF0LD_1RG0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RC1LC_1LF0RD_1LG0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0RE1RC_0RF0LC_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0RE1RC_0RF0LC_1LD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0RE1RC_0RF0LC_1LD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0RE1RC_0RF0LE_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15801_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0RE1RC_0RF0LE_0LC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15801_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RG_0LC0LE_0RF0LA_1RC---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LG_0RC0RE_0LF0RA_1LC---_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15801_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RD_0LE0RA_1LA1RF_0RG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
