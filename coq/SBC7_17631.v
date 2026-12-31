(* SBC7_17631.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17631) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17631_00 : ~halts (TM_from_str "1RB---_1LB0RC_1RD1LD_0LE0RG_0LF0RA_1LC0LE_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LD1RD_0RE0LG_0RF0LA_1RC0RE_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17631_01 : ~halts (TM_from_str "1RB---_1LC0LA_1LE1LD_0LB0RG_0RE1LF_1RD0LD_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE1RD_0RB0LG_0LE1RF_1LD0RD_0LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17631_02 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LA_0RE0RE_1LB1RF_1LF0RG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RA_0LE0LE_1RB1LF_1RF0LG_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17631_03 : ~halts (TM_from_str "1RB---_1LC0LC_0LE1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17631_04 : ~halts (TM_from_str "1RB---_1LC0LC_0RE1LD_0LE0LB_1LF0RG_1LC0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LE1RD_0RE0RB_1RF0LG_1RC0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17631_05 : ~halts (TM_from_str "1RB---_1LC0LC_0RE1LD_0LE0LB_1LF0RG_1RC0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LE1RD_0RE0RB_1RF0LG_1LC0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17631_06 : ~halts (TM_from_str "1RB---_1LC0LE_0LA1RD_0LG0RE_0RF0LD_1LD1LC_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RA1LD_0RG0LE_0LF0RD_1RD1RC_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17631_07 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_---1RE_1LF0RG_0RC1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_---1LE_1RF0LG_0LC1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17631_08 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_1LA1RE_1LF0RC_1RB1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_1RA1LE_1RF0LC_1LB1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17631_09 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_1LC1RE_1LF0RG_1RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_1RC1LE_1RF0LG_1LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17631_10 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_1LF1RE_1LF0RG_0RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_1RF1LE_1RF0LG_0LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17631_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0RF_1RA0RF_0LD0RC_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0LF_1LA0LF_0RD0LC_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17631_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_1RA0RF_1RD0RC_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_1LA0LF_1LD0LC_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17631_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE1LA_0RC0RC_1LG1RE_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE1RA_0LC0LC_1RG1LE_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17631_14 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1RC_1LG1RE_1LF1RD_0LB0LE_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD1LC_1RG1LE_1RF1LD_0RB0RE_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
