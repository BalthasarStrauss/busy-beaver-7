(* SBC7_13923.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13923) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13923_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1LD_1RB1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13923_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1RD_0RD0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13923_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1RD_0RD1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13923_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1RD_0RD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13923_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13923_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA0LG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA0RG_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13923_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA1LG_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA1RG_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13923_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA1LG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA1RG_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13923_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_1LA0LF_1LD0RA_0LA1LG_1RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_1RA0RF_1RD0LA_0RA1RG_1LG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13923_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0LA_1LA0LF_1LD0RA_1RG0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0RA_1RA0RF_1RD0LA_1LG0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13923_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0LD_0LA0RA_1LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0RD_0RA0LA_1RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13923_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0LD_0LA1RC_1LF0RA_1LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0RD_0RA1LC_1RF0LA_1RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13923_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0LF_1LA1LB_0RB1RG_1LD0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13923_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0LG_0LA1RC_1LF0RA_1LA1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0RG_0RA1LC_1RF0LA_1RA1RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13923_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0RC_1LA0LF_1LD0RC_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0LC_1RA0RF_1RD0LC_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
