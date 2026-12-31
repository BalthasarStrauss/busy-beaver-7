(* SBC7_16482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_00 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RE1LD_1LE0LF_1RD0LA_0LE1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_0LE1RD_1RE0RF_1LD0RA_0RE1LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_01 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RF1RD_0RE0LF_1LF0RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_0LF1LD_0LE0RF_1RF0LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_02 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RF1RD_0RE0LF_1LF0RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_0LF1LD_0LE0RF_1RF0LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_03 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RB1RD_0RE0LF_1LF0RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LB1LD_0LE0RF_1RF0LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_04 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_05 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16482_06 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RD1LA_1RE---_1LF0RF_1RC0RA_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16482_07 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RD1RC_1LE0RA_0LG0LF_---0LD_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_08 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RD1RD_0RE0LF_1LF0RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LD1LD_0LE0RF_1RF0LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16482_09 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RE1LD_1LE0LC_1RF1LA_1RA0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LE1RD_1RE0RC_1LF1RA_1LA0RD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_10 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1RD_0RE0LF_1LF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LF1LD_0LE0RF_1RF1LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_11 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1RD_0RE0LF_1LF1RB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_1LF1LD_0LE0RF_1RF1LB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16482_12 : ~halts (TM_from_str "1RB1LG_0LC0RC_0RD1RC_1LE0RA_0LF---_1LC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16482_13 : ~halts (TM_from_str "1RB1LG_0LC0RC_0RE1RD_0RE---_1LF1RA_0RA0LB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16482_14 : ~halts (TM_from_str "1RB1LG_0LC0RC_1LF1RD_0RE1LE_1LA0RG_0LD---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
