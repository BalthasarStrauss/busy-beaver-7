(* SBC7_17455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17455_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LE0LB_1LF1LA_1RB0LC_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RE0RB_1RF1RA_1LB0RC_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17455_01 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LE0RF_1LF0RC_0RG0LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RE0LF_1RF0LC_0LG0RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17455_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LE0RF_1LF0RC_1RB0LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RE0LF_1RF0LC_1LB0RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17455_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_1LE0LC_1LF0LG_1LA0RD_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_1RE0RC_1RF0RG_1RA0LD_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17455_04 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_1LE0RA_1LF0LG_1LA1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_1RE0LA_1RF0RG_1RA1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17455_05 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_1LE0RG_1RF0LG_1LA1LF_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_1RE0LG_1LF0RG_1RA1RF_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17455_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RB1LD_1LE1LF_0LF1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LB1RD_1RE1RF_0RF1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17455_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LE_0LF0LF_1RA0RG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RE_0RF0RF_1LA0LG_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17455_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_0LC1LE_1LB0RF_0LG0LD_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_0RC1RE_1RB0LF_0RG0RD_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17455_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_1LE1LB_1LC0LF_0LC1RD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_1RE1RB_1RC0RF_0RC1LD_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17455_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_1LE1LA_0LF0LF_0LC1LB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LG0RD_1RE1RA_0RF0RF_0RC1RB_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17455_11 : ~halts (TM_from_str "1RB---_1LC1LD_0RG0LD_1RE1LG_0RB0LF_0LD0RD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LG0RD_1LE1RG_0LB0RF_0RD0LD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17455_12 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LB0LC_1RC0RF_1RG0LF_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RB0RC_1LC0LF_1LG0RF_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17455_13 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1RD_0RC1RD_0LG0LF_0RD1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RA1LD_0LC1LD_0RG0RF_0LD1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17455_14 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_1LE1RD_1LB1RC_0LB0LG_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_1RE1LD_1RB1LC_0RB0RG_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
