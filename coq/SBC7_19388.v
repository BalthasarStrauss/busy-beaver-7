(* SBC7_19388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19388_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE0RG_1RB1RF_0RD0RE_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19388_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1RG_1LC1RF_0RD0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19388_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1RG_1LC1RF_0RD0RE_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19388_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LD_0LE0RF_1RC0LF_0RB1RG_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RD_0RE0LF_1LC0RF_0LB1LG_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_19388_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LF_0RE0LB_0RF1RE_1LG1RF_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RF_0LE0RB_0LF1LE_1RG1LF_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=010110 d1a=- *)
Lemma sbc7_19388_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LF_1RE1RF_0RA1RE_0RG0RD_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [0] [1] [1;1;0] [1] [0;1;0;1;1;1] [0;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19388_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_0RE0LG_1RF1RE_0RA0RC_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19388_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_1RD1RE_0RA0RF_0RC0LA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19388_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LG_1RE0LC_0RA1RF_0RG0LG_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19388_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RC1LG_0RC0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LC1RG_0LC0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19388_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1RB_0LD0LB_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1LB_0RD0RB_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19388_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1RB_0RC0LB_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1LB_0LC0RB_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19388_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1RD0RE_1RA1RF_0RC1LG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19388_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LF_1RE0RA_1RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19388_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LF_1RE1LD_0RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
