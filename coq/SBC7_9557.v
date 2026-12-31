(* SBC7_9557.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9557) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_9557_00 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_0LE0LA_0RF0LC_1RG1RD_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9557_01 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0LG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0RG_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_9557_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9557_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE1LF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE1RF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9557_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LE0LD_0LA0LG_0RE1RB_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1RE0RD_0RA0RG_0LE1LB_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9557_05 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RD1RA_0RF0LA_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9557_06 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RE0LD_0LA0LG_0RE0LG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1LE0RD_0RA0RG_0LE0RG_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9557_07 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RE0LD_0LA0LG_0RE0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1LE0RD_0RA0RG_0LE0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9557_08 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RE0LD_0LA0LG_0RE1LF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1LE0RD_0RA0RG_0LE1RF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9557_09 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_0RF0LA_0LD0LF_1LB0LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LG_0LF0RA_0RD0RF_1RB0RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9557_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1RC0LE_1RF0LE_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9557_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1RC1RA_1RF0LE_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9557_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1RC1RA_1RF0LE_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9557_13 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1RD1RA_0RF0LA_0LG0LC_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9557_14 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1RD1RA_0RF0LA_1RC0LC_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
