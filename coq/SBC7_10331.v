(* SBC7_10331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10331_00 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0LC_1LF0RF_0LA1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0RC_1RF0LF_0RA1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10331_01 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0RE_1LE0RF_0RC0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0LE_1RE0LF_0LC0RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10331_02 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0RE_1LE0RF_0RC0LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0LE_1RE0LF_0LC0RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10331_03 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_1LC0RE_1LE0RF_0RC0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_1RC0LE_1RE0LF_0LC0RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10331_04 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_1LC0RE_1LE0RF_0RC0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_1RC0LE_1RE0LF_0LC0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10331_05 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_1LC0RE_1LE0RF_0RC0LG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_1RC0LE_1RE0LF_0LC0RG_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10331_06 : ~halts (TM_from_str "1RB1LG_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE0RD_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10331_07 : ~halts (TM_from_str "1RB1LG_1LC---_0LD1LC_1RD1RE_0RA0RF_1RE0RD_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10331_08 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10331_09 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10331_10 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10331_11 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10331_12 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10331_13 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10331_14 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
