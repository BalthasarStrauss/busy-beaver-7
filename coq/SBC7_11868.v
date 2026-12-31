(* SBC7_11868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11868_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RF0LC_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG1RD_1RE0RG_1LF0RC_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11868_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0RB_1RF0LC_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG1RD_1RE0LB_1LF0RC_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11868_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE1LB_1RF0LC_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG1RD_1RE1RB_1LF0RC_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11868_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE1LB_1RF0RD_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG1RD_1RE1RB_1LF0LD_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11868_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE1RB_1RF0LC_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG1RD_1RE1LB_1LF0RC_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11868_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE1RG_1RA0LC_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RG1RD_1RE1LG_1LA0RC_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11868_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1RE0LB_1RA1LE_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11868_07 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1LE0RA_0LF0LF_1RG0LC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11868_08 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1LE0RA_0LF0LF_1RG0LC_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11868_09 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1LE0RA_0LF1LA_1RG0LC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11868_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LB_1LE1RG_0LF0RC_1RC1LE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11868_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1LF_1LC0RA_1RE0RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11868_12 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1LF_1LC0RA_1RE0RG_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11868_13 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1LF_1LC0RA_1RE0RG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11868_14 : ~halts (TM_from_str "1RB1RF_0LC---_0RD1LC_1RE0LB_1LF1RA_0RE0LG_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
