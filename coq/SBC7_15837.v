(* SBC7_15837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15837_00 : ~halts (TM_from_str "1RB1LE_0LC---_0RE1RD_0RC0LF_1LF1LD_0LG0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_0LE1LD_0LC0RF_1RF1RD_0RG0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15837_01 : ~halts (TM_from_str "1RB1LE_0LC---_0RE1RD_1LA0RC_1LF0RG_1RC0RA_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15837_02 : ~halts (TM_from_str "1RB1LE_0LC---_1LA0RD_1RC1LD_1LF0LG_0LA0LE_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1RA0LD_1LC1RD_1RF0RG_0RA0RE_1LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15837_03 : ~halts (TM_from_str "1RB1LE_0LC---_1LF1RD_0RE1RB_1RC0LG_0LA0LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1RF1LD_0LE1LB_1LC0RG_0RA0RF_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15837_04 : ~halts (TM_from_str "1RB1LE_0LC---_1LG1RD_0RE---_0LF0RG_0RC0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1RG1LD_0LE---_0RF0LG_0LC0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15837_05 : ~halts (TM_from_str "1RB1LE_0LC---_1LG1RD_0RE---_0LF1RF_0RC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1RG1LD_0LE---_0RF1LF_0LC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15837_06 : ~halts (TM_from_str "1RB1LE_0LC---_1LG1RD_0RE0RB_0LF1LF_0RC0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1RG1LD_0LE0LB_0RF1RF_0LC0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15837_07 : ~halts (TM_from_str "1RB1LE_0LC---_1RB1RD_0RE1RG_1LF0RC_1LG0LG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LB1LD_0LE1LG_1RF0LC_1RG0RG_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15837_08 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15837_09 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15837_10 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15837_11 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_1RA0LC_1LG1RF_1RD0RE_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15837_12 : ~halts (TM_from_str "1RB1LE_0LC---_1RF1RD_0LA0RC_0LF1LB_0RG0LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LF1LD_0RA0LC_0RF1RB_0LG0RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15837_13 : ~halts (TM_from_str "1RB1LE_0LC---_1RF1RD_0LA1RE_1LC0LC_0RE1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15837_14 : ~halts (TM_from_str "1RB1LE_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
