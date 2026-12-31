(* SBC7_12709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB1LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB1RA_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1LG_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1RG_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12709_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RA_1RB1LF_0LB1RG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LA_1LB1RF_0RB1LG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LA_0LE0RE_0RG1LF_0LB1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RA_0RE0LE_0LG1RF_0RB1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE---_0RG1LF_0LB0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE---_0LG1RF_0RB0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_06 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE1RG_1RB1LF_0LB1LA_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE1LG_1LB1RF_0RB1RA_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_07 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LG_0LE0RE_1RB1LF_0LB1RC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RG_0RE0LE_1LB1RF_0RB1LC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=001101 d1=000101 d1a=- *)
Lemma sbc7_12709_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RA_0LE0RF_0LF1LC_1RG1LD_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LA_0RE0LF_0RF1RC_1LG1RD_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D E [1] [1] [0;1] [1] [0;0;1;1;0;1] [0;0;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_09 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RE_1RB1RF_0LF1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LE_1LB1LF_0RF1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12709_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RG_1RB1LF_0LB1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LG_1LB1RF_0RB1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12709_11 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE1RG_1RB1LF_0LB1LA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE1LG_1LB1RF_0RB1RA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12709_12 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RC_0LE0RF_0RB1LF_0LG0LA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LC_0RE0LF_0LB1RF_0RG0RA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12709_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_0LE1RG_1RB0LF_0RC1LD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12709_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_1LB1LF_0RF1LE_1LG0LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LE_1RB1RF_0LF1RE_1RG0RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.
