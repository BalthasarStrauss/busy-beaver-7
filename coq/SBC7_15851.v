(* SBC7_15851.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15851) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15851_00 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD1RC_1LA0LF_0LD0LA_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LD1LC_1RA0RF_0RD0RA_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15851_01 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RF1LD_1RA1LF_0RB0LC_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15851_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RF1RD_0LA---_1LB1LC_0RE0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LF1LD_0RA---_1RB1RC_0LE0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15851_03 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RF1RD_0LA---_1LB1RF_0RE0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LF1LD_0RA---_1RB1LF_0LE0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15851_04 : ~halts (TM_from_str "1RB1LE_0LC0RG_0LA0RD_0RE0LB_1LC1LF_0LG---_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_0RA0LD_0LE0RB_1RC1RF_0RG---_1LD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15851_05 : ~halts (TM_from_str "1RB1LE_0LC0RG_0LA1RD_0RE0LF_1LC0RC_0RB1LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_0RA1LD_0LE0RF_1RC0LC_0LB1RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15851_06 : ~halts (TM_from_str "1RB1LE_0LC0RG_0LA1RD_0RE1RF_1LC0RC_0RB1LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_0RA1LD_0LE1LF_1RC0LC_0LB1RF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15851_07 : ~halts (TM_from_str "1RB1LE_0LC0RG_0LE0RD_0RC---_0LF0RE_1LA0LF_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_0RE0LD_0LC---_0RF0LE_1RA0RF_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15851_08 : ~halts (TM_from_str "1RB1LE_0LC0RG_0LE0RD_0RC---_0LF0RE_1LA0RC_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_0RE0LD_0LC---_0RF0LE_1RA0LC_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15851_09 : ~halts (TM_from_str "1RB1LE_0LC0RG_0RF1RD_0RE---_1LF0RB_0LA0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_0LF1LD_0LE---_1RF0LB_0RA0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15851_10 : ~halts (TM_from_str "1RB1LE_0LC0RG_0RG1RD_0RE---_1LF0RB_0LA0LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_0LG1LD_0LE---_1RF0LB_0RA0RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15851_11 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0LD_0LE1RE_0RF1RC_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15851_12 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0LD_0LE1RE_0RF1RC_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15851_13 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0LD_0LE1RE_0RF1RC_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15851_14 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0LD_0LE1RE_0RF1RF_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
