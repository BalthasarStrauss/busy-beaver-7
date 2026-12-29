(* SBC7_3176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3176_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_0LA0RE_0RC0LB_0RF1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3176_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_0LA0RE_0RC0LB_0RF1RG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3176_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_0LA0RE_0RC0LE_0RF1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3176_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_0LA0RE_0RC1LD_0RF1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3176_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LF_1RA0RF_1RB1LA_1LG1RD_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3176_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RA_0LA0RD_1LF0RG_1RG1LF_0LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3176_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_3176_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LD_0RA0RG_1RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3176_08 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RC0LF_0LA0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3176_09 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RF0LD_0LB0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3176_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1RF_0RF0LD_1LD0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3176_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE0RF_1LG1LF_0LE0LA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE0LF_1RG1RF_0RE0RA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3176_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE0RF_1LG1LF_0LE0LA_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE0LF_1RG1RF_0RE0RA_0LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3176_13 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE0RF_1LG1LF_0LE0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE0LF_1RG1RF_0RE0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3176_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE0RF_1LG1LF_0LG0LA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE0LF_1RG1RF_0RG0RA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
