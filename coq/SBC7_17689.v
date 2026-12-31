(* SBC7_17689.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17689) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17689_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LC_1RD1LF_1LC1RB_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RC_1LD1RF_1RC1LB_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17689_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0RF1LC_0LD1RB_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0LF1RC_0RD1LB_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17689_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0RF1LC_0LD1RB_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0LF1RC_0RD1LB_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17689_03 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LG0LA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RG0RA_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17689_04 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LG1LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RG1RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17689_05 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_1RG0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_1LG0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17689_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RA_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RA0LA_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17689_07 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RF_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RA0LF_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17689_08 : ~halts (TM_from_str "1RB---_0RC1LD_1RD0RA_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD0LA_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17689_09 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0RA0LF_1LB1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0LA0RF_1RB1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_17689_10 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_1LB1LF_0RA0RF_0LG0LA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_1RB1RF_0LA0LF_0RG0RA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17689_11 : ~halts (TM_from_str "1RB---_0RC1LE_0LC1RD_0RE0RC_1LF0LA_1LB0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RC1LD_0LE0LC_1RF0RA_1RB0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17689_12 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LA_0LF1RG_0RA0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RA_0RF1LG_0LA0RB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17689_13 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LG_0LF0LA_0RA0LD_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RG_0RF0RA_0LA0RD_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17689_14 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1RC1LB_1LF0LA_0RG0LB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1LC1RB_1RF0RA_0LG0RB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
