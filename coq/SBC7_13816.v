(* SBC7_13816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_00 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA---_1LF1LD_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA---_1RF1RD_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_01 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA0LF_1LD1LG_0LA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA0RF_1RD1RG_0RA1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_02 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA0LF_1LD1RG_0LA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA0RF_1RD1LG_0RA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_03 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA0LG_1RF0RA_0LF1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA0RG_1LF0LA_0RF1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_04 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA1LD_1LF1LD_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LA1LD_1RA1RD_1RF1RD_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13816_05 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RE0RD_1LB0LD_0RF1LD_1RG0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13816_06 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RE0RD_1LB1RG_1RF1LF_1LC0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_07 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1LD_1RA---_0LB1LF_1RG0LB_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1RD_1LA---_0RB1RF_1LG0RB_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_08 : ~halts (TM_from_str "1RB0LE_0LC0RB_0RF1RD_1LA0LG_1LD0RF_1LC1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_0LF1LD_1RA0RG_1RD0LF_1RC1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_09 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1RD_1LA0LG_0LF1LD_0RC---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1LD_1RA0RG_0RF1RD_0LC---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13816_10 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1RD_1LA0LG_1LF1LD_0LB---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1LD_1RA0RG_1RF1RD_0RB---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_11 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1RD_1LA0LG_1LF1LD_0RB---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1LD_1RA0RG_1RF1RD_0LB---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_12 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1RD_1LA0LG_1LF1LD_0RB---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1LD_1RA0RG_1RF1RD_0LB---_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13816_13 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RA1RD_1LA0LG_1LF1LD_0RB---_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LA1LD_1RA0RG_1RF1RD_0LB---_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13816_14 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RF0LD_0LE1LA_0RC1LB_1RG---_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LB_1LF0RD_0RE1RA_0LC1RB_1LG---_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
