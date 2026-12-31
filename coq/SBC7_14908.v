(* SBC7_14908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14908_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG0RD_0LC1LE_0LF1LA_1LD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG0LD_0RC1RE_0RF1RA_1RD0RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14908_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG0RD_1LB1LE_0LF1LA_1LD0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG0LD_1RB1RE_0RF1RA_1RD0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14908_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG0RD_1LB1LE_0LF1LA_1LD0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG0LD_1RB1RE_0RF1RA_1RD0RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14908_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG0RD_1LB1LE_0LF1LA_1LD0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG0LD_1RB1RE_0RF1RA_1RD0RF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14908_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG0RD_1LB1LE_0LF1LA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG0LD_1RB1RE_0RF1RA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14908_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG1LD_1RB0LB_0LF0RG_0LD---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG1RD_1LB0RB_0RF0LG_0RD---_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14908_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG1LD_1RE---_1RB1LF_0LC1LG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG1RD_1LE---_1LB1RF_0RC1RG_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14908_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RD0RD_1LB1LE_0LF1LA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LD0LD_1RB1RE_0RF1RA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14908_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RD0RD_1LB1LE_0LF1LA_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LD0LD_1RB1RE_0RF1RA_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14908_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RD0RD_1LB1LE_0LF1LG_1LD0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LD0LD_1RB1RE_0RF1RG_1RD0RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14908_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LA---_0LB1LF_0RA0LG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_1RA---_0RB1RF_0LA0RG_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14908_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC0RE_0LA1RF_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14908_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC0RE_0LA1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14908_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC0RE_0LA1RF_1RG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14908_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RB_0LA1RF_0RG1LD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
