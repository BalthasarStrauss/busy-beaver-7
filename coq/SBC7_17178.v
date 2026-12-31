(* SBC7_17178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17178_00 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LG1RD_0RG1RE_1LA---_0RC0LF_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17178_01 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_0RE1RF_0LB0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17178_02 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_0RE1RF_0LB0RA_0RG---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17178_03 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_0RE1RF_1LF0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17178_04 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LC1RF_0LB0RA_0RG---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17178_05 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LC1RF_0LD0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17178_06 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LC1RF_0LD0RA_0RG---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17178_07 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LC1RF_1LF0RA_0RG---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17178_08 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_0LG1LE_---1LF_1LB0RA_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_0RG1RE_---1RF_1RB0LA_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17178_09 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_0RD1LE_1LG1LF_1LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_0LD1RE_1RG1RF_1RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17178_10 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_0RE1LE_1LG1LF_1LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_0LE1RE_1RG1RF_1RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17178_11 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_0RG1LE_---1LF_1LB0RA_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_0LG1RE_---1RF_1RB0LA_1RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17178_12 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_0RG1LE_---1LF_1LB0RA_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_0LG1RE_---1RF_1RB0LA_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17178_13 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_0RG1LE_---1LF_1LB0RA_1RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_0LG1RE_---1RF_1RB0LA_1LG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17178_14 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_1RE1LE_1LG1LF_1LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_1LE1RE_1RG1RF_1RB0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
