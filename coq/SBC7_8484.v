(* SBC7_8484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8484_00 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1LF_0LA1RF_1LD1RC_0RE0LG_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1RF_0RA1LF_1RD1LC_0LE0RG_0LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8484_01 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1LF_0LA1RF_1LD1RC_0RE0LG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1RF_0RA1LF_1RD1LC_0LE0RG_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8484_02 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RC_0RE0LG_1LF1LB_0LA0LF_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1LC_0LE0RG_1RF1RB_0RA0RF_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8484_03 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RD_0RE0LG_1LF1LB_0LA0RD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1LD_0LE0RG_1RF1RB_0RA0LD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8484_04 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RD_0RE1RF_1LF1RF_0LA0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_0RD1LD_0LE1LF_1RF1LF_0RA0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8484_05 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_0LA0RB_0RE1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8484_06 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_0LA0RB_0RE1LD_0RG0RC_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8484_07 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_0LE0RB_0LA1LE_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8484_08 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE0RB_0LA1LE_0RG0RD_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8484_09 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE0RB_0LA1LE_0RG0RD_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8484_10 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE0RB_0LA1LE_0RG0RD_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8484_11 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8484_12 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8484_13 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_8484_14 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
