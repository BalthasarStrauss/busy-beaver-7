(* SBC7_18956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18956_00 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD0LE_0LE1RF_0RA1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD0RE_0RE1LF_0LA1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18956_01 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RG_0RE0RB_0RC1LA_---0LG_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18956_02 : ~halts (TM_from_str "1RB0RD_0RC1LF_1RD0LD_0RE1RG_1LF1RC_0LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18956_03 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD0LE_0LE1RF_0RA1LF_0LA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1RG_1RD0RE_0RE1LF_0LA1RF_0RA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18956_04 : ~halts (TM_from_str "1RB0RD_0RC1LG_1LD1RE_0LE0RB_1RF0LF_0RC1LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18956_05 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18956_06 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD1LF_0LE1RB_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LC_1RD1RF_0RE1LB_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_18956_07 : ~halts (TM_from_str "1RB0RD_0RC1RD_0LD0LB_1LE0RA_1RA0LF_0LG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0;1;0] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_18956_08 : ~halts (TM_from_str "1RB0RD_0RC1RD_0LD0LD_1LE0RA_1RA0LF_0LG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0;1;0] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_18956_09 : ~halts (TM_from_str "1RB0RD_0RC1RD_0LD1LG_1LE0RA_1RA0LF_0LG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [0;1;0;1] [0] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18956_10 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1RE1RG_1LE0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_18956_11 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LB0LD_1LE0RA_1RA0LF_0LG0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [0;1;0;1] [0] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18956_12 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD1RB_0LE0RA_1RG1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_1RD1LB_0RE0LA_1LG1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_18956_13 : ~halts (TM_from_str "1RB0RD_0RC1RE_1LD0LC_0LE0LG_0RF0LE_1RA---_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18956_14 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
