(* SBC7_14012.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14012) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_00 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RA0LD_1LA---_0LC0RF_1RG1LF_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LA0RD_1RA---_0RC0LF_1LG1RF_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_01 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RA0LD_1LA1LF_0LC0RF_1RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LA0RD_1RA1RF_0RC0LF_1LG---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_02 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RA0LD_1RA1LF_0LD0RD_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LA0RD_1LA1RF_0RD0LD_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_03 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RA0RD_---1LE_0LF0RF_1RA1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LA0LD_---1RE_0RF0LF_1LA1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_04 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RE0LD_1RA1LF_0LD0RD_0LA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LE0RD_1LA1RF_0RD0LD_0RA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_05 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RF0LD_1LA---_0LC1RC_1RB0LG_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LF0RD_1RA---_0RC1LC_1LB0RG_1RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14012_06 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RF0LD_1LA---_1RG1LC_0RG1RF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14012_07 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RF0LD_1LA---_1RG1LC_0RG1RF_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_08 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RG0LD_1RA0LA_1RB0RF_1RC---_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_09 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LA0LD_1RA1LF_0LD0RD_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RA0RD_1LA1RF_0RD0LD_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_10 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LE0LD_1RA1LF_0LD0RD_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RE0RD_1LA1RF_0RD0LD_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14012_11 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA0RF_0LD0RD_0LC---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA0LF_0RD0LD_0RC---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14012_12 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA0RF_1RF0RD_0LC---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA0LF_1LF0LD_0RC---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_13 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA1LF_0LD0RD_0LA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA1RF_0RD0LD_0RA1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14012_14 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RA0LD_1RA1LF_0LD0RC_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1LA0RD_1LA1RF_0RD0LC_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
