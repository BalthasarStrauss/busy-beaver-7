(* SBC7_14771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14771_00 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD0LB_1RA0RG_0RF1RE_1LD0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14771_01 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD0LB_1RA0RG_0RF1RE_1LG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14771_02 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD0LB_1RA1RG_0RF1RE_1LD0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_03 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_04 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_05 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_0LA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_0RA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_06 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_07 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_0RC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_0LC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_08 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_1RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_1LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_09 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_1RA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_1LA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_14771_10 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD1LB_1RA0LB_0LF0RA_1RA1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD1RB_1LA0RB_0RF0LA_1LA1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14771_11 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RB0RA_0LC1RF_0LF---_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14771_12 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RB0RA_1LC1RF_0LF---_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14771_13 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RB0RA_1LE1RF_0LF---_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14771_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD0LC_1RA1LA_1LD0LF_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD0RC_1LA1RA_1RD0RF_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
