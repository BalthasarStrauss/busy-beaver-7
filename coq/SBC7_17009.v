(* SBC7_17009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_17009_00 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LE_1LA---_0LB1LF_0LC0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RE_1RA---_0RB1RF_0RC0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A B [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_17009_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LE_1LA---_0LB1LF_0LC0LG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RE_1RA---_0RB1RF_0RC0RG_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A B [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_17009_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LE_1LA---_0LB1LF_0LC0LG_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RE_1RA---_0RB1RF_0RC0RG_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A B [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_17009_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LG_1LA0LC_0LF1LE_1RC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RG_1RA0RC_0RF1RE_1LC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_0LA1RA_1RF0LB_1LC1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_05 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_0LA1RG_0LC0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_0LA1RG_1LF0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_07 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_0LA1RG_1RF0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_08 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_0RE1RA_1LF0LG_1LC1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17009_09 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_0RE1RG_1LF0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_10 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0LA1RA_1RF0LB_0LG---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_11 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0LA1RA_1RF0LB_1LC---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_12 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0LA1RA_1RF0LB_1LC---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_13 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0LE1RA_---0LF_0LG0RA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17009_14 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0LE1RA_---0LF_1LC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
