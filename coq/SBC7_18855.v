(* SBC7_18855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18855_00 : ~halts (TM_from_str "1RB0RB_0LC1RE_0RF1LD_0LE1RA_1RF0LC_1LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18855_01 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RA1LD_1LB0LF_0RA0RF_1LB0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18855_02 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RE1LD_1LB1LF_0RD0LF_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_1LE1RD_1RB1RF_0LD0RF_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18855_03 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RE1LD_1LB1LF_0RD0LG_0RA---_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_1LE1RD_1RB1RF_0LD0RG_0LA---_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18855_04 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RE1LD_1LB1LF_0RD0LG_0RA---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_1LE1RD_1RB1RF_0LD0RG_0LA---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18855_05 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RE1LD_1LB1LF_0RD1RD_0RA0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_1LE1RD_1RB1RF_0LD1LD_0LA0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18855_06 : ~halts (TM_from_str "1RB0RB_0LC1RF_---1RD_0LE1LD_1RA1RF_1RG0RA_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18855_07 : ~halts (TM_from_str "1RB0RB_0LC1RF_---1RD_0LE1LD_1RE1RF_1RG0RA_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18855_08 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB---_0LG0RE_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18855_09 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB1RG_0LE0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18855_10 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB1RG_0RD1LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18855_11 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB0LF_0RA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18855_12 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LE1RD_0RB---_0LA1LB_1RG0RC_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18855_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RE1LD_1LB1LG_0LB0LB_0RD0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1LE1RD_1RB1RG_0RB0RB_0LD0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18855_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RF1LD_1LE1LF_0RE1LB_0RA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1LF1RD_1RE1RF_0LE1RB_0LA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
