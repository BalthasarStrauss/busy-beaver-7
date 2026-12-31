(* SBC7_20053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_00 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1LE0LF_0RF0LB_---0LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1RE0RF_0LF0RB_---0RG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_01 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1LE0LF_0RF0LB_---1LG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1RE0RF_0LF0RB_---1RG_1LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_02 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1LE0LF_0RF0LB_---1LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1RE0RF_0LF0RB_---1RG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20053_03 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD1RC_0RA1LE_1LF0LF_1LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD1LC_0LA1RE_1RF0RF_1RB1RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20053_04 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD1RC_1RA1LE_0RB0LF_0LB1LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD1LC_1LA1RE_0LB0RF_0RB1RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20053_05 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB0RF_1RF1LE_0RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20053_06 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LB0RF_1RF1RC_1LC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_09 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_0LF0LE_1RE0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_0RF0RE_1LE0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LA_0RA0RB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RA_0LA0LB_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LA_0RA0RB_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RA_0LA0LB_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LE_0RA0RB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RE_0LA0LB_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LF_1LG0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RF_1RG0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20053_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LF_1LG0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RF_1RG0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
