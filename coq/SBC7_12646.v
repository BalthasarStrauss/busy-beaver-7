(* SBC7_12646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12646_00 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1RE_1LB1RF_0RB1RG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12646_01 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LB_0RE0LD_1LB1RF_0RB1RA_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12646_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RG0LD_0LE0LA_1RD1LF_1LB0RB_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG0RD_0RE0RA_1LD1RF_1RB0LB_0LF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12646_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RG0RD_1LE0RA_0LF0LC_0LG0LE_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LG0LD_1RE0LA_0RF0RC_0RG0RE_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_12646_04 : ~halts (TM_from_str "1RB---_0LC1LB_0RE0LD_1RA1LB_1RF0RB_0RG0RE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12646_05 : ~halts (TM_from_str "1RB---_0LC1LC_0RE1RD_1LB0RB_0RF0LB_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12646_06 : ~halts (TM_from_str "1RB---_0LC1LD_0LE1LA_1LF1RE_0RD0LF_0LG0RG_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RE1RA_1RF1LE_0LD0RF_0RG0LG_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12646_07 : ~halts (TM_from_str "1RB---_0LC1LD_0LF0RD_1RE0LC_0LF0RG_1LD1LF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF0LD_1LE0RC_0RF0LG_1RD1RF_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12646_08 : ~halts (TM_from_str "1RB---_0LC1LD_0LF1LA_0LE0RD_1RF1LC_0RG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF1RA_0RE0LD_1LF1RC_0LG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12646_09 : ~halts (TM_from_str "1RB---_0LC1LD_0RC1RD_1RE0RC_1LF0LC_1LA1LG_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LC1LD_1LE0LC_1RF0RC_1RA1RG_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12646_10 : ~halts (TM_from_str "1RB---_0LC1LD_0RF0LD_0LE0RD_1RC1LG_1LD0RD_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LF0RD_0RE0LD_1LC1RG_1RD0LD_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12646_11 : ~halts (TM_from_str "1RB---_0LC1LD_1LD0RC_0LE0RD_1RA1LF_0LG0LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RD0LC_0RE0LD_1LA1RF_0RG0RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12646_12 : ~halts (TM_from_str "1RB---_0LC1LD_1LG0LD_0LE0RF_1RF1LB_0RG0RD_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RG0RD_0RE0LF_1LF1RB_0LG0LD_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12646_13 : ~halts (TM_from_str "1RB---_0LC1LD_1RC1RD_0RE0LB_1LA0RF_1RG0RA_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12646_14 : ~halts (TM_from_str "1RB---_0LC1LE_0LF0RD_1LE0LB_0LF0RE_1RA1LG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RF0LD_1RE0RB_0RF0LE_1LA1RG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
