(* SBC7_1127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1127_00 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA1RG_1RD0RF_0RD---_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1127_01 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RF0LD_1LE0RC_1RB0LA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1127_02 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RF1LD_0RD0LE_1LA0RC_1RE0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_1127_03 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RG0LD_1LE---_1LF0LC_1LA0RC_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0LC_1LG0RD_1RE---_1RF0RC_1RA0LC_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_1127_04 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RG0LD_1LE---_1LF0LC_1LA1LG_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0LC_1LG0RD_1RE---_1RF0RC_1RA1RG_0LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1127_05 : ~halts (TM_from_str "1RB0LA_1LB1RC_---0LD_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1127_06 : ~halts (TM_from_str "1RB0LA_1LB1RC_0LD1LD_1LA0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1127_07 : ~halts (TM_from_str "1RB0LA_1LC---_0LE0RD_0RF1LC_1RD0LA_0LA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1127_08 : ~halts (TM_from_str "1RB0LA_1LC---_0LE0RD_0RF1LC_1RD0LA_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1127_09 : ~halts (TM_from_str "1RB0LA_1LC---_0LE0RD_0RF1LC_1RD0LA_1LE1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1127_10 : ~halts (TM_from_str "1RB0LA_1LC---_0LE1LD_0LC0LC_1RE1RF_0RG0RD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1127_11 : ~halts (TM_from_str "1RB0LA_1LC---_0LF0RD_0RE0LD_1LC1RG_1RD0LA_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1127_12 : ~halts (TM_from_str "1RB0LA_1LC---_0RA0LD_0LE0LC_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LA0RD_0RE0RC_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1127_13 : ~halts (TM_from_str "1RB0LA_1LC---_0RA0LD_0LE0RB_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LA0RD_0RE0LB_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1127_14 : ~halts (TM_from_str "1RB0LA_1LC---_0RA0LD_0LE1RB_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LA0RD_0RE1LB_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
