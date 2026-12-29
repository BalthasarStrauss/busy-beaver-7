(* SBC7_4403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4403_00 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4403_01 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4403_02 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4403_03 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4403_04 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4403_05 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4403_06 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4403_07 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4403_08 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4403_09 : ~halts (TM_from_str "1RB0LG_1LC---_0LE0RD_0RF0LB_1RD1RB_1RA1RG_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4403_10 : ~halts (TM_from_str "1RB0LG_1LC---_0LG1LD_1RE0LF_1RC0RF_1RG0RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_0RG1RD_1LE0RF_1LC0LF_1LG0LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4403_11 : ~halts (TM_from_str "1RB0LG_1LC---_0RE1LD_0LE1LD_1RE1RF_0RA0RG_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4403_12 : ~halts (TM_from_str "1RB0LG_1LC---_0RE1RD_0LE1LD_1RE1RF_0RA0RG_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4403_13 : ~halts (TM_from_str "1RB0LG_1LC---_0RG0LD_1LE1LA_1RF0RE_1LC1RE_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_0LG0RD_1RE1RA_1LF0LE_1RC1LE_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_4403_14 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG1LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG1RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
