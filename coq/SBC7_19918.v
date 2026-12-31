(* SBC7_19918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19918_00 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RF_0LE---_1LB0LE_1LE0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LF_0RE---_1RB0RE_1RE0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19918_01 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RF_1LE---_1LB0LE_1LE0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LF_1RE---_1RB0RE_1RE0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19918_02 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RF_1LE---_1LB0LE_1LE1RG_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LF_1RE---_1RB0RE_1RE1LG_1LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19918_03 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RG_1LE1RA_0RA1RE_0LB0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19918_04 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1LG_1LE1RA_0LB---_0LB1RF_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19918_05 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RC_0RB1LE_---1RB_1LB0LG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD0LC_0LB1RE_---1LB_1RB0RG_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_19918_06 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RA_1LE1RG_---0LB_1LG0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0LA_1RE1LG_---0RB_1RG0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_19918_07 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RD_1LE1RG_---0LB_1LG0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0LD_1RE1LG_---0RB_1RG0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19918_08 : ~halts (TM_from_str "1RB1LF_1RC0LB_0LC0LD_1RE0RD_0LA0RA_1LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0RC0RD_1LE0LD_0RA0LA_1RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19918_09 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LC_0LE1RE_1LA0RB_1LC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RC_0RE1LE_1RA0LB_1RC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19918_10 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LC_0LE1RE_1LA0RB_1LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RC_0RE1LE_1RA0LB_1RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19918_11 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LC_0LE1RG_1LA---_1LC0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RC_0RE1LG_1RA---_1RC0RB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19918_12 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LC_0LE1RG_1LA---_1LC1LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RC_0RE1LG_1RA---_1RC1RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19918_13 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LC_0LE1RG_1LA1LB_1LC1RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RC_0RE1LG_1RA1RB_1RC1LE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19918_14 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD0LC_0LE1RG_1RD1LA_1LC0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD0RC_0RE1LG_1LD1RA_1RC0RB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
