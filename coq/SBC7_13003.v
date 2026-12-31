(* SBC7_13003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13003_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0RB_1RE1LF_0RF0LG_1LG0LA_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD0LB_1LE1RF_0LF0RG_1RG0RA_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13003_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG0LE_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG0RE_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13003_02 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG1LF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG1RF_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_13003_03 : ~halts (TM_from_str "1RB---_0LC0LF_0LD1LB_1RE0LA_1RB0RF_1RG1LC_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_0RD1RB_1LE0RA_1LB0LF_1LG1RC_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13003_04 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1LD_0LE0LC_1LC0RA_1RG1RF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LE1RD_0RE0RC_1RC0LA_1LG1LF_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13003_05 : ~halts (TM_from_str "1RB---_0LC0LG_0LF1RD_0RE0LB_1LC1LA_1RB1LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF1LD_0LE0RB_1RC1RA_1LB1RE_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13003_06 : ~halts (TM_from_str "1RB---_0LC0LG_0LF1RD_0RE0LB_1LC1LA_1RD1LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF1LD_0LE0RB_1RC1RA_1LD1RE_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13003_07 : ~halts (TM_from_str "1RB---_0LC0LG_0RF0LD_0LE1LA_1RC1LB_1LD0RD_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LF0RD_0RE1RA_1LC1RB_1RD0LD_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13003_08 : ~halts (TM_from_str "1RB---_0LC0LG_0RG0RD_1RE1RC_0LE1LF_1LG1LA_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13003_09 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1RC_1RE0LC_0RA1RF_1RG0LE_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13003_10 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1LB1LB_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1RB1RB_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13003_11 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_0LE0RF_0RF1LA_1LB0RB_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_0RE0LF_0LF1RA_1RB0LB_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13003_12 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13003_13 : ~halts (TM_from_str "1RB---_0LC0RB_0RF1LD_1LE0LG_1RB1LC_1RD0LA_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LF1RD_1RE0RG_1LB1RC_1LD0RA_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13003_14 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE0LG_1RF0LB_1LG1LB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_0RE0RG_1LF0RB_1RG1RB_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
