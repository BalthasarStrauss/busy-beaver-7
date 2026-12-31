(* SBC7_14249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_00 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE0LD_1RA1LG_---0RF_0LD0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LE0RD_1LA1RG_---0LF_0RD0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14249_01 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RE1LD_1LB1RF_---1RD_0RG0RA_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_02 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RF0LD_1LA---_0LB0RE_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LF0RD_1RA---_0RB0LE_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_03 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RF0LD_1RA1LG_---0RF_0LD0RF_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LF0RD_1LA1RG_---0LF_0RD0LF_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_04 : ~halts (TM_from_str "1RB0LF_1LC1LE_1RF0LD_1RA1LG_---0RF_0LD0RF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_1LF0RD_1LA1RG_---0LF_0RD0LF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_05 : ~halts (TM_from_str "1RB0LF_1LC1LF_---0LD_1RE1LG_1RB---_0LD0RF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_---0RD_1LE1RG_1LB---_0RD0LF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_06 : ~halts (TM_from_str "1RB0LF_1LC1LF_---0RD_0LA1LE_0RB---_0LG0RF_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_---0LD_0RA1RE_0LB---_0RG0LF_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_07 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_08 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_09 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14249_10 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LD0LB_1LE---_1RA0LG_0LE0RF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0RD0RB_1RE---_1LA0RG_0RE0LF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_11 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LE0LD_0RC1LG_1RA---_0LD0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0RE0RD_0LC1RG_1LA---_0RD0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_12 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RA0LD_1LE---_1RB0LG_1RD1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0LA0RD_1RE---_1LB0RG_1LD1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14249_13 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RC1RD_1LE0RD_0RB1LG_0LE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0LC1LD_1RE0LD_0LB1RG_0RE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14249_14 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LF0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1RF0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
