(* SBC7_11326.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11326) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_11326_00 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_0RC0RC_1LF0LE_0LG1LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_0LC0LC_1RF0RE_0RG1RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_11326_01 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_1LA0RC_1LF0LE_0LG1LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_1RA0LC_1RF0RE_0RG1RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11326_02 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_1LE0LG_1LF1LD_1RC0LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_1RE0RG_1RF1RD_1LC0RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11326_03 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_1LE0LG_1LF1LD_1RC1RE_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_1RE0RG_1RF1RD_1LC1LE_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11326_04 : ~halts (TM_from_str "1RB1RD_1LC---_1RE1RA_0LE1RF_0LA1LE_0RC0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1110 d1a=1 *)
Lemma sbc7_11326_05 : ~halts (TM_from_str "1RB1RD_1LC---_1RF0LD_1LE0RC_0LC0LE_0RG0RA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LF0RD_1RE0LC_0RC0RE_0LG0LA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11326_06 : ~halts (TM_from_str "1RB1RD_1LC---_1RF0LD_1LE1RG_1LC0LB_0LA0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LF0RD_1RE1LG_1RC0RB_0RA0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11326_07 : ~halts (TM_from_str "1RB1RD_1LC---_1RF0RA_0LE0LA_1RF1LD_0RG0RF_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11326_08 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_0LE0RC_0RF1RE_0LB0LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11326_09 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_0LE0RC_0RF1RE_0LB0LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11326_10 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_0LE0RC_0RF1RE_0LB0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11326_11 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_0LE0RC_0RF1RE_0LB0LE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11326_12 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_0LE0RC_0RF1RE_1LE0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11326_13 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1LD_0LE0RC_0RF1RE_1LE0LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11326_14 : ~halts (TM_from_str "1RB1RD_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
