(* SBC7_12329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12329_00 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_0LF0RC_0LD0RA_1RA1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE0LD_0RF0LC_0RD0LA_1LA1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_12329_01 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_0LF0RC_0LD1RA_1RA1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE0LD_0RF0LC_0RD1LA_1LA1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12329_02 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_0RG0LC_1RF0LA_1RC1LA_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12329_03 : ~halts (TM_from_str "1RB1RG_1LC---_1LF0RD_0RF0RE_1RC1RD_1RA0LB_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12329_04 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1RE0LG_0RF0RE_1RC1RD_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12329_05 : ~halts (TM_from_str "1RB1RG_1LC---_1RB0LD_1RE1LC_1LF1RG_1RA1LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12329_06 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LB_1RE1LD_0RA1RF_0LG0RE_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12329_07 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LD_1RE1LF_1LF1LG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12329_08 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0RC_0RE0RA_1LF1RF_0LG0LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12329_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1RD_0RF0LE_0LG1LF_1RA1RG_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12329_10 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1RD_0RF0LE_1LF1LD_1RA0RG_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010111 d1a=- *)
Lemma sbc7_12329_11 : ~halts (TM_from_str "1RB1RG_1LC---_1RE1LD_1LE0RC_0LF0RG_1LC1RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LE1RD_1RE0LC_0RF0LG_1RC1LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12329_12 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_0LE0LF_0LC1LE_0RG0RA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LF0RD_0RE0RF_0RC1RE_0LG0LA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12329_13 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_0LE0RC_0LC1LE_0RG0RA_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LF0RD_0RE0LC_0RC1RE_0LG0LA_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12329_14 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_0RE1LC_1RC1RG_1RA1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
