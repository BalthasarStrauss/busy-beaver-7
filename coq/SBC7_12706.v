(* SBC7_12706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12706_00 : ~halts (TM_from_str "1RB---_0LC1LC_0LD0RC_1RE1LF_0RF0LB_1LG1LA_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_0RD0LC_1LE1RF_0LF0RB_1RG1RA_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12706_01 : ~halts (TM_from_str "1RB---_0LC1LD_0LF0LD_1RE1LG_1LB0RB_0LA0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF0RD_1LE1RG_1RB0LB_0RA0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12706_02 : ~halts (TM_from_str "1RB---_0LC1LD_0LF1LA_1LG1LE_1RF1LC_0RD0LG_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0RF1RA_1RG1RE_1LF1RC_0LD0RG_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12706_03 : ~halts (TM_from_str "1RB---_0LC1LD_1LD0RC_0LE0RD_1RF1LG_1RB0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RD0LC_0RE0LD_1LF1RG_1LB0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12706_04 : ~halts (TM_from_str "1RB---_0LC1LE_1LA0RD_0LE1RB_1LF0LA_1RG1LD_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RA0LD_0RE1LB_1RF0RA_1LG1RD_0LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12706_05 : ~halts (TM_from_str "1RB---_0LC1LE_1RE1LD_0LE1LG_0RF0LB_1LG0RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LE1RD_0RE1RG_0LF0RB_1RG0LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12706_06 : ~halts (TM_from_str "1RB---_0LC1LF_1RE1LD_0LE1LA_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LE1RD_0RE1RA_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12706_07 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0LD_1LE0RA_1LC0LD_1RG0RB_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12706_08 : ~halts (TM_from_str "1RB---_0LC1LG_0LF1LD_0RE0RG_1LB1RF_1RG1RA_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12706_09 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LB_1LB1LA_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RB_1RB1RA_0LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12706_10 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LG_1LB1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RG_1RB1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12706_11 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1LD_0LE0RF_0RF0LG_1LG0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LE1RD_0RE0LF_0LF0RG_1RG0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12706_12 : ~halts (TM_from_str "1RB---_0LC1RD_0LD1LC_1RA1RE_0LC1RF_0RD0RG_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12706_13 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0LA0LA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12706_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0RC0LA_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
