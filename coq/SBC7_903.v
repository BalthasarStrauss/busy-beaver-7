(* SBC7_903.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 903) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_903_00 : ~halts (TM_from_str "1RB---_1RC---_0RD0LF_1RE0RC_1RF0RG_0LG0LC_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_903_01 : ~halts (TM_from_str "1RB---_1RC---_0RD0LF_1RE0RC_1RF1RB_0LG0LC_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_903_02 : ~halts (TM_from_str "1RB---_1RC---_0RD1RC_1LD1LE_0LG0LF_1LE0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_903_03 : ~halts (TM_from_str "1RB---_1RC---_1LD1RD_0RF0LE_0LG1LD_1RC0RB_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_903_04 : ~halts (TM_from_str "1RB---_1RC---_1LD1RD_0RG0LE_0LF1RE_1RA1LD_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_903_05 : ~halts (TM_from_str "1RB---_1RC---_1RD0LD_0RE1LF_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_903_06 : ~halts (TM_from_str "1RB---_1RC---_1RD0LF_1RE1RC_1LC0RG_0LA1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_903_07 : ~halts (TM_from_str "1RB---_1RC---_1RD1RA_1RE0LF_1LD0RG_1LE0LD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC---_1LD1LA_1LE0RF_1RD0LG_1RE0RD_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_903_08 : ~halts (TM_from_str "1RB---_1RC---_1RD1RF_1LE0RC_1LG0LF_1LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_903_09 : ~halts (TM_from_str "1RB---_1RC---_1RD1RF_1LE0RC_1RG0LF_1LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_903_10 : ~halts (TM_from_str "1RB---_1RC---_1RD1RG_1LE0RC_1LF0LD_0LA1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_903_11 : ~halts (TM_from_str "1RB---_1RC---_1RD1RG_1LE0RC_1RF0LD_0LA1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_903_12 : ~halts (TM_from_str "1RB---_1RC---_1RD1RG_1RE0LF_0LD1LE_1RA1LD_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_903_13 : ~halts (TM_from_str "1RB---_1RC0LA_0RD0LD_1RE0RA_0LF0LF_1RA1LG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_903_14 : ~halts (TM_from_str "1RB---_1RC0LA_0RD0LF_1RE1RG_1LF0LB_0LG0LF_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_0LD0RF_1LE1LG_1RF0RB_0RG0RF_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
