(* SBC7_3525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3525_00 : ~halts (TM_from_str "1RB0LE_1LC---_0LE0RD_1RF1LC_1LD1RG_1RE0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3525_01 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1RD_0RA0RE_1RC0RC_0LG1LF_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3525_02 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1RD_0RA0RE_1RC0RG_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3525_03 : ~halts (TM_from_str "1RB0LE_1LC---_0LF1RD_0RG0LA_0LF---_1RD1LG_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0RF1LD_0LG0RA_0RF---_1LD1RG_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3525_04 : ~halts (TM_from_str "1RB0LE_1LC---_0RD1LD_1LE0RE_0LF0RE_1RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0LD1RD_1RE0LE_0RF0LE_1LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3525_05 : ~halts (TM_from_str "1RB0LE_1LC---_0RD1LD_1LE0RE_0LF1LC_1RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0LD1RD_1RE0LE_0RF1RC_1LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3525_06 : ~halts (TM_from_str "1RB0LE_1LC---_0RD1LD_1LE0RE_0LF1RC_1RC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0LD1RD_1RE0LE_0RF1LC_1LC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3525_07 : ~halts (TM_from_str "1RB0LE_1LC---_0RD1LD_1RA1RG_1RC1LF_0LE0RC_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3525_08 : ~halts (TM_from_str "1RB0LE_1LC---_0RD1LD_1RA1RG_1RC1LF_0LE0RC_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3525_09 : ~halts (TM_from_str "1RB0LE_1LC---_0RD1LD_1RA1RG_1RC1LF_0LE0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3525_10 : ~halts (TM_from_str "1RB0LE_1LC---_0RE0LD_1RE0LA_0RF0LG_0LA1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3525_11 : ~halts (TM_from_str "1RB0LE_1LC---_0RF0LD_1LE0LA_1LC0RG_1RE1RE_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0LF0RD_1RE0RA_1RC0LG_1LE1LE_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3525_12 : ~halts (TM_from_str "1RB0LE_1LC---_0RF1LD_1LE1LA_0LF0LD_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC---_0LF1RD_1RE1RA_0RF0RD_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3525_13 : ~halts (TM_from_str "1RB0LE_1LC---_0RG1RD_0LE0LC_1RF1LD_0RG0RC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3525_14 : ~halts (TM_from_str "1RB0LE_1LC---_0RG1RD_0LE0LC_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
