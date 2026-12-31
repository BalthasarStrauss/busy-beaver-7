(* SBC7_11157.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11157) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11157_00 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RD0LB_0LF0RE_1RA1RC_1LC0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11157_01 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RD0LB_1LF0RE_1RA1RC_0RC0LG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11157_02 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RF1LD_0LE1RD_0LC0LB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11157_03 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RF1LD_0LE1RD_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11157_04 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RF1LD_0LE1RD_0LC0RD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11157_05 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RF1LD_0LE1RD_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11157_06 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RF1RB_0LE1RE_0LC0LB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0000 d1a=0001 *)
Lemma sbc7_11157_07 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LD0LC_1RE1LB_0RF1RA_1RE0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RD0RC_1LE1RB_0LF1LA_1LE0LG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;0;0;0] [0;1;0;1] [0;0;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0000 d1a=0001 *)
Lemma sbc7_11157_08 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LD0LC_1RE1LB_0RF1RA_1RE0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RD0RC_1LE1RB_0LF1LA_1LE0LG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;0;0;0] [0;1;0;1] [0;0;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11157_09 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE0LD_1RA0LF_1RD0RA_1RB0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_11157_10 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RF1LD_1LE0RE_0LB0LG_1LB0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0LF1RD_1RE0LE_0RB0RG_1RB0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11157_11 : ~halts (TM_from_str "1RB1RC_1LC1LF_0LD0LD_1RE0LA_1RB0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_11157_12 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RE0LD_1RE1LB_1LB0RA_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_0LE0RD_1LE1RB_1RB0LA_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_11157_13 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RE0LD_1RE1RC_1LB0RA_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_0LE0RD_1LE1LC_1RB0LA_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11157_14 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RF0LD_1RE0LE_1RB0LG_1RD0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
