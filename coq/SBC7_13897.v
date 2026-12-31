(* SBC7_13897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13897_00 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RD_0LA1LB_1RF0RA_1LF0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LD_0RA1RB_1LF0LA_1RF0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13897_01 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RD_0LA1LB_1RF1RC_1LF0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LD_0RA1RB_1LF1LC_1RF0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13897_02 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RD_0LA1RB_1RF0RA_1LF0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LD_0RA1LB_1LF0LA_1RF0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13897_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RF_0LA0LB_1RC0RA_0LA0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LF_0RA0RB_1LC0LA_0RA0LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13897_04 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RF_0LA0LB_1RC0RA_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LF_0RA0RB_1LC0LA_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13897_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RF_0LA0LB_1RC0RA_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LF_0RA0RB_1LC0LA_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13897_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RF_0LA0LB_1RC0RA_0LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LF_0RA0RB_1LC0LA_0RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13897_07 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RG_0LA0LF_1RC---_1LC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LG_0RA0RF_1LC---_1RC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13897_08 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD0RG_1LA---_1LF1LD_0LA1LF_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD0LG_1RA---_1RF1RD_0RA1RF_0LF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13897_09 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1LA_0LA1LF_1RC---_1LC0RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1RA_0RA1RF_1LC---_1RC0LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13897_10 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1LD_0RE---_0LF1RF_1LG0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1RD_0LE---_0RF1LF_1RG0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13897_11 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA---_0LF1LD_0RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13897_12 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA---_0LF1LD_0RB1RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13897_13 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA---_0LF1LD_0RG0RD_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13897_14 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RA_0LA---_0LF1RD_0RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
