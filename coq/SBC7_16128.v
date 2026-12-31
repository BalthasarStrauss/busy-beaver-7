(* SBC7_16128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RG_0LA1LF_1RD1LD_---0LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LG_0RA1RF_1LD1RD_---0RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RG_0LA1LF_1RD1LG_---0LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LG_0RA1RF_1LD1RG_---0RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RG_0RE---_0LB1LF_0LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LG_0LE---_0RB1RF_0RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RG_0RE---_1RE1LF_0LA0LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LG_0LE---_1LE1RF_0RA0RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RG_0RE0LA_0LB0LF_1RC---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LG_0LE0RA_0RB0RF_1LC---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16128_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF0LG_0RC0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF0RG_0LC0RD_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16128_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LA_0RG0LD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RA_0LG0RD_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LB_0RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RB_0LC0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16128_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LB_0RG0LD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RB_0LG0RD_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16128_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LC_1RG0LD_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RC_1LG0RD_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16128_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LF_0RC0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RF_0LC0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16128_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LA_0LA---_0LF1LG_0RC0LD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RA_0RA---_0RF1RG_0LC0RD_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
