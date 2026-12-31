(* SBC7_16056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16056_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA---_0LF0RG_0RC0LD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA---_0RF0LG_0LC0RD_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16056_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA0LD_1LF0RA_1LC1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA0RD_1RF0LA_1RC1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA0RA_0LF0RG_1LC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA0LA_0RF0LG_1RC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_03 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_0LA0RD_1LF0LD_1LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RG_0RA0LD_1RF0RD_1RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16056_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LG_1LE1RA_0LA0RF_0RG0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16056_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RA_1LE1LB_1RG0RF_0RB0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16056_06 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RA_1LE1RA_1RG0RF_0RB0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA---_0LF0RG_0RC0LD_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_0LC0RD_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA---_0LF0RG_0RC0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_0LC0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA---_0LF0RG_0RC0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_0LC0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA---_0LF0RG_0RC0LD_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_0LC0RD_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_11 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA---_0LF0RG_0RC0LD_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_0LC0RD_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_12 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA---_0LF0RG_0RC0LD_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_0LC0RD_1LF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16056_13 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RB_0LA0LG_0LF0RC_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1LB_0RA0RG_0RF0LC_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16056_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1RF_0RA0RB_0LA1RG_1RD---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
