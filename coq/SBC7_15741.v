(* SBC7_15741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15741_00 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD0LG_1LE0LC_0RC0RF_0RB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1RD0RG_1RE0RC_0LC0LF_0LB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A D [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15741_01 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LE_1RF0LB_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15741_02 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LG_0RF0LA_1RC0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15741_03 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0LG_0RF0LB_1RC0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15741_04 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_0LA0RF_0RD1RG_0RC0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15741_05 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LD1RE_1RA0LE_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15741_06 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RB_1LE0LG_0RG0LF_0LA---_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD1LB_1RE0RG_0LG0RF_0RA---_0LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15741_07 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LE0LG_0RA0LF_1LA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD1LE_0RE0RG_0LA0RF_1RA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15741_08 : ~halts (TM_from_str "1RB1LD_0RC1LE_0LD1RA_1RE1RF_1LF0RG_---0LA_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15741_09 : ~halts (TM_from_str "1RB1LD_0RC1LE_0LD1RF_1LB0LG_0LF1RA_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0RD1LF_1RB0RG_0RF1LA_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_15741_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD---_0RE0RF_1LE0LF_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD---_0LE0LF_1RE0RF_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15741_11 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15741_12 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15741_13 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15741_14 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0LA_1LD1LB_---0LF_1LG0LA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0RA_1RD1RB_---0RF_1RG0RA_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
