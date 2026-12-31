(* SBC7_19075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19075_00 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RD1LB_0RE0LA_1RF0LC_1LB0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19075_01 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RD1LB_0RE0LF_1RF0LC_1LB0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19075_02 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RD1LB_1RE0LA_1RF1RE_1LB0RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19075_03 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RD1LB_1RE0LF_1RF1RE_1LB0RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19075_04 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LE_0RA---_0LC0RB_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RE_0LA---_0RC0LB_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19075_05 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LE_0RA---_0LC0RB_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RE_0LA---_0RC0LB_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19075_06 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LE_0RA---_0LC0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RE_0LA---_0RC0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19075_07 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LE_0RA---_0LC0RF_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RE_0LA---_0RC0LF_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19075_08 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LE_0RA---_0LC0RG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RE_0LA---_0RC0LG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19075_09 : ~halts (TM_from_str "1RB0RF_0LC0LG_1RE1LD_1LB1LE_0RA---_0LC0RG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RG_1LE1RD_1RB1RE_0LA---_0RC0LG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19075_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_0RC1RD_0LE---_1RF0LF_0RG1LB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19075_11 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE0LF_1LB1RC_0RE1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19075_12 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_0LF1LF_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19075_13 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1LF_0RG---_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19075_14 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1LF_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
