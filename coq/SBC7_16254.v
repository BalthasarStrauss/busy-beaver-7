(* SBC7_16254.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16254) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16254_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0LC_0LA0RB_0RE1LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RA_0LB1LB_0RE0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LF_0RA0LA_0RB1RB_0LE0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_02 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RB_0LA1LB_0LB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_03 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RB_0LF1RE_0RD0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_04 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RB_0LF1RE_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_05 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RB_0LF1RF_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RB_0RF1LB_0RD0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_07 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RB_0RF1LB_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0LA0RB_0RF1RF_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16254_09 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1RB_0LA0LF_1LD0RC_0LA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD1LB_0RA0RF_1RD0LC_0RA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=110000 d1a=1 *)
Lemma sbc7_16254_10 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LG_0RE---_0LA0RF_1RD0RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RG_0LE---_0RA0LF_1LD0LA_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;1;0;0;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=110000 d1a=1 *)
Lemma sbc7_16254_11 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD0LG_0RE---_0LA0RF_1RD0RA_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD0RG_0LE---_0RA0LF_1LD0LA_1LE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;1;0;0;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16254_12 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RG1RD_0LA---_0LF0RB_1RC0LA_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16254_13 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LD---_1LE0LG_0RF0LD_0RA0LG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_1RD---_1RE0RG_0LF0RD_0LA0RG_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16254_14 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LD0LD_1LE---_0RF0LF_0RA0LG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1RC_1RD0RD_1RE---_0LF0RF_0LA0RG_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
