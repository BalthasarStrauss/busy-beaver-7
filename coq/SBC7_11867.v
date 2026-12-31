(* SBC7_11867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11867_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE1RG_1RA0RA_0RG0RE_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11867_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LD_1LE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11867_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LD_1RE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11867_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1RD_1LE0RA_1LF1LD_1RD0LG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RD1LD_1RE0LA_1RF1RD_1LD0RG_0LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11867_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA1LE_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11867_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA1LG_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11867_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1RE0LB_1RA1LE_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7B mir=False T0=80000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11867_07 : ~halts (TM_from_str "1RB1RF_0LC---_0LF1LD_1LE0LB_1RA0RC_0LG0RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 80000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11867_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LF1LD_1LE0LB_1RA1LE_0RG0RA_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11867_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LF1LD_1RE0LB_1RA1LE_0RG0RA_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_11867_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LG0RD_1RE0LC_0LA0RA_1LG0RD_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG0LD_1LE0RC_0RA0LA_1RG0LD_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_11867_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LG0RD_1RE0LC_0LA0RA_1LG1RB_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG0LD_1LE0RC_0RA0LA_1RG1LB_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=- *)
Lemma sbc7_11867_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LB_0RA1LG_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11867_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LB_1RA1LE_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11867_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LB_1RA1LG_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
