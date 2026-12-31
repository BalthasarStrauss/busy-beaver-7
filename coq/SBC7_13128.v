(* SBC7_13128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13128_00 : ~halts (TM_from_str "1RB---_0LC1LG_1LD0LC_1LE1LB_1LF0RG_1LA0RD_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RD0RC_1RE1RB_1RF0LG_1RA0LD_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13128_01 : ~halts (TM_from_str "1RB---_0LC1LG_1LF1LD_1LE1RG_0LC0LB_1LA0RB_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RF1RD_1RE1LG_0RC0RB_1RA0LB_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13128_02 : ~halts (TM_from_str "1RB---_0LC1LG_1RD0LD_0RE0LD_1LB1RF_0RB1RA_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13128_03 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LB_1LG1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RB_1RG1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13128_04 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LG_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RG_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13128_05 : ~halts (TM_from_str "1RB---_0LC1RA_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13128_06 : ~halts (TM_from_str "1RB---_0LC1RA_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13128_07 : ~halts (TM_from_str "1RB---_0LC1RB_1LB1LD_1RE0LE_0LG0RF_0RC1LC_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RB1RD_1LE0RE_0RG0LF_0LC1RC_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13128_08 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1LD_0LE0RF_0RF0LG_1LB0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LE1RD_0RE0LF_0LF0RG_1RB0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13128_09 : ~halts (TM_from_str "1RB---_0LC1RC_0LD1LA_1RG1LE_0LG0RF_1LC0RC_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0RD1RA_1LG1RE_0RG0LF_1RC0LC_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13128_10 : ~halts (TM_from_str "1RB---_0LC1RD_1LB1LD_1RE0LF_1LG1RC_0LG0RF_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RB1RD_1LE0RF_1RG1LC_0RG0LF_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13128_11 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_0RC1LF_1LD1LB_0LG0RF_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1LE0RD_0LC1RF_1RD1RB_0RG0LF_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13128_12 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0RD_1LC0RF_0RF0LE_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13128_13 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_1RF0RG_1RG0RD_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13128_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0LA0LE_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
