(* SBC7_17760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17760_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1RC1LE_1LF1RE_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1LC1RE_1RF1LE_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17760_01 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RF0LE_1LB1LD_1RC1LB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_0LF0RE_1RB1RD_1LC1RB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17760_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RD_1RE0RC_1LF1RC_1LB1LF_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LD_1LE0LC_1RF1LC_1RB1RF_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17760_03 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1LE0LD_1LF0LG_1RC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1RE0RD_1RF0RG_1LC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17760_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RB_1RF0LE_0LG1LA_1LG0RE_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LB_1LF0RE_0RG1RA_1RG0LE_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17760_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LA_1RF0LE_1LG1LC_0LC0RB_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RA_1LF0RE_1RG1RC_0RC0LB_1RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17760_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_1LF1LE_1LD0LD_1LA0RC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_1RF1RE_1RD0RD_1RA0LC_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17760_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LA_0LB1LE_0LF1LE_1RA0LC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RA_0RB1RE_0RF1RE_1LA0RC_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17760_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0LF1LE_1LD0LD_1LG0RA_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_0RF1RE_1RD0RD_1RG0LA_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17760_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_1LF1LE_1LD0LD_1LA1LG_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_1RF1RE_1RD0RD_1RA1RG_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=001100 d1a=001 *)
Lemma sbc7_17760_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LD_1LE0LG_1LF0LE_1RC0LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RD_1RE0RG_1RF0RE_1LC0RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [0;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17760_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LB0RD_1LE0RB_1LF0LA_1LG1LF_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0RB0LD_1RE0LB_1RF0RA_1RG1RF_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17760_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LB0RD_1LE0RB_1LF0LA_1LG1LF_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0RB0LD_1RE0LB_1RF0RA_1RG1RF_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17760_13 : ~halts (TM_from_str "1RB---_1RC1LB_0LB0RD_1LE0RB_1LF1LA_1LG1LF_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0RB0LD_1RE0LB_1RF1RA_1RG1RF_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17760_14 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LG1LF_0LC0RG_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RG1RF_0RC0LG_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
