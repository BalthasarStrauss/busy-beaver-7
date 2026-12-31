(* SBC7_11107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11107_00 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_1LG0RF_1RA1RC_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11107_01 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_1LC1LE_1LG0RF_1RA1RC_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11107_02 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0RD_1RG0LE_1LF0RC_1LD1LF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11107_03 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0RE0RD_1RA0LG_1LG1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0RD_0LE0LD_1LA0RG_1RG1LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11107_04 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11107_05 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11107_06 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11107_07 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE1RE_0LC0LC_1RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11107_08 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE1RE_0LC0LC_1RG0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11107_09 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE1RE_0LC0LD_0RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11107_10 : ~halts (TM_from_str "1RB1RC_1LC---_1RF1LD_1LE1RE_0LC0LD_0RG0RF_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11107_11 : ~halts (TM_from_str "1RB1RC_1LC---_1RG0LD_0LE0RC_1RF0LB_1LA1LC_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LG0RD_0RE0LC_1LF0RB_1RA1RC_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11107_12 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_11107_13 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1RD_1RF1LE_0LC0LD_0RE1RB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11107_14 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RE0LD_1LE0LF_1LF0RG_0LB---_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RA_0LE0RD_1RE0RF_1RF0LG_0RB---_1RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
