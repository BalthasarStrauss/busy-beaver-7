(* SBC7_6232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6232_00 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_0RF0LB_1RA0RD_1LC1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6232_01 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_0RF0LB_1RA0RD_1LC1RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6232_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RA0LC_1LD0LE_0LG1RF_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_1LA0RC_1RD0RE_0RG1LF_0LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6232_03 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RA0LC_1LD0LE_1LE1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_1LA0RC_1RD0RE_1RE1LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6232_04 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RA0LC_1LD0LE_1LE1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_1LA0RC_1RD0RE_1RE1LG_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6232_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RA0LC_1LD0LE_1LE1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_1LA0RC_1RD0RE_1RE1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6232_06 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RA0LC_1LD0LE_1LG1RF_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_1LA0RC_1RD0RE_1RG1LF_1RD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_6232_07 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RA0LC_1LD0LE_1RG0RD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE0LD_1LA0RC_1RD0RE_1LG0LD_1LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6232_08 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RG0LC_1RF0LA_0LE0RG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6232_09 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RG0LC_1RF0LE_0LA0RG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6232_10 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RG0LC_1RF0LE_1LC0RG_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6232_11 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LC0RA_1RD0LG_0RE0LF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RC0LA_1LD0RG_0LE0RF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6232_12 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LC0RA_1RD0LG_0RE0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RC0LA_1LD0RG_0LE0RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6232_13 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LC0RA_1RD0LG_0RE0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RC0LA_1LD0RG_0LE0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6232_14 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LC0RA_1RD0LG_0RE0LF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RC0LA_1LD0RG_0LE0RF_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
