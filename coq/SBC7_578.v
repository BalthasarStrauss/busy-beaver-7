(* SBC7_578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_578_00 : ~halts (TM_from_str "1RB---_1LB1RC_1LG0LD_1LE0RE_1RF0LC_1LG0RA_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1RG0RD_1RE0LE_1LF0RC_1RG0LA_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_578_01 : ~halts (TM_from_str "1RB---_1LB1RC_1LG0LD_1LE0RE_1RF0LC_1RC0RA_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1RG0RD_1RE0LE_1LF0RC_1LC0LA_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_578_02 : ~halts (TM_from_str "1RB---_1LB1RC_1RA0RD_0LE0RF_1RF0LF_0RG0LF_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_578_03 : ~halts (TM_from_str "1RB---_1LB1RC_1RA0RD_0LE0RF_1RF1LD_0RG0LG_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_578_04 : ~halts (TM_from_str "1RB---_1LB1RC_1RE1LD_0LC0RE_0RF0LF_1LD1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_578_05 : ~halts (TM_from_str "1RB---_1LB1RC_1RE1RD_1RC0LF_1LD0RG_0LA1LE_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_578_06 : ~halts (TM_from_str "1RB---_1LB1RC_1RF0LD_1LA1LE_1LC0RG_1RE1RC_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_578_07 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1LD_0RA0LE_1RA0LG_0RE0RA_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_578_08 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1LD_0RA0LE_1RA0LG_0RE0RG_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_578_09 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_0LE0RF_1LG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_578_10 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_0LE0RF_1RG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_578_11 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_1LE0RF_1LG0LD_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_578_12 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_1LE0RF_1LG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_578_13 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_1LE0RF_1RG0LD_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_578_14 : ~halts (TM_from_str "1RB---_1LB1RC_1RG0RD_1LE0RC_0LF0LD_0RA0LD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
