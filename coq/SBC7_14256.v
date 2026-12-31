(* SBC7_14256.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14256) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14256_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LC_0LD0RE_1RA---_0RC0LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RC_0RD0LE_1LA---_0LC0RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A C [1] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14256_01 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LC_0LE0RD_1LD0RF_1RB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RC_0RE0LD_1RD0LF_1LB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14256_02 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LC_0LE0RD_1LD0RF_1RB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RC_0RE0LD_1RD0LF_1LB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_14256_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LD_0LE1LE_1RA0RG_---1RG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A E [1] [1] [0;1;0] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_14256_04 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LB1LA_0RB1RE_0RF1RB_1LG1LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [0] [0] [1;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14256_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RF0LD_0RE0LA_0LC0RF_0RB0LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14256_06 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RF0LD_0RE0LA_0LC0RG_0RB1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14256_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA---_0LF1LA_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA---_0RF1RA_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14256_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA---_0LF1LA_0LG0RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA---_0RF1RA_0RG0LA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14256_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA---_0LF1LA_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA---_0RF1RA_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14256_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA---_0RA0LE_1LG0RE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14256_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0LB_0LF1LD_0LG0RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA0RB_0RF1RD_0RG0LA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14256_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0LB_0LF1LD_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA0RB_0RF1RD_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14256_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0LC_0LF0LG_1LG0RA_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA0RC_0RF0RG_1RG0LA_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14256_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA0LC_0LF1LA_1LG0RA_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_---0RD_1RA0RC_0RF1RA_1RG0LA_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
