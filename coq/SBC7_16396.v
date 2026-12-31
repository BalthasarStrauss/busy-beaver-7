(* SBC7_16396.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16396) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_16396_00 : ~halts (TM_from_str "1RB1LF_0RC1LD_0LD0RA_0RE0LA_1LF0LC_1LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_0RD0LA_0LE0RA_1RF0RC_1RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_16396_01 : ~halts (TM_from_str "1RB1LF_0RC1LD_0LD0RA_0RE0LA_1LF0LC_1LG---_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_0RD0LA_0LE0RA_1RF0RC_1RG---_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16396_02 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RA_1LE1LD_0LA0LF_0RD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1RA1LA_1RE1RD_0RA0RF_0LD0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F F [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16396_03 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_16396_04 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD1RB_1LE0LF_0LA0LE_0RB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD1LB_1RE0RF_0RA0RE_0LB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_16396_05 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD1RB_1LE0LF_0LA0LE_0RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD1LB_1RE0RF_0RA0RE_0LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16396_06 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD1RE_1LE0LA_0RG0LB_1LB---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD1LE_1RE0RA_0LG0RB_1RB---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16396_07 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD1RE_1LE0LA_0RG0LB_1LB---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD1LE_1RE0RA_0LG0RB_1RB---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16396_08 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD1RE_1LE0LA_0RG0LB_1LB---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD1LE_1RE0RA_0LG0RB_1RB---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16396_09 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD1RE_1LE0LA_0RG0LB_1LB---_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD1LE_1RE0RA_0LG0RB_1RB---_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16396_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1LG_1LB0LB_0RA0LA_0LD---_0RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1RG_1RB0RB_0LA0RA_0RD---_0LG1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16396_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16396_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16396_13 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16396_14 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
