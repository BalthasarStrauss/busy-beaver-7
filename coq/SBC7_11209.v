(* SBC7_11209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11209_00 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LA1RF_0LC1LE_1RC0LD_1RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_11209_01 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD0LG_1LE0RA_0RD0LF_1LC1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1LC_1RD0RG_1RE0LA_0LD0RF_1RC1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11209_02 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD0RD_0RF0LE_0LC0LD_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11209_03 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11209_04 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11209_05 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LD1RF_0RA0LE_1LA1LE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11209_06 : ~halts (TM_from_str "1RB1RD_0LC---_0LD0LB_1LE1LF_0RF0LG_1LB1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11209_07 : ~halts (TM_from_str "1RB1RD_0LC---_0LD0LB_1LE1LF_0RF0RF_1LB1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_0RD0RB_1RE1RF_0LF0LF_1RB1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11209_08 : ~halts (TM_from_str "1RB1RD_0LC---_0LE1LD_1LB0LC_1RE1RF_0RG0LE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11209_09 : ~halts (TM_from_str "1RB1RD_0LC---_0LE1LD_1LB0LC_1RE1RF_0RG0RB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11209_10 : ~halts (TM_from_str "1RB1RD_0LC---_0LE1LD_1LB0LC_1RE1RF_0RG0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11209_11 : ~halts (TM_from_str "1RB1RD_0LC---_0LE1LD_1LB0LC_1RE1RF_0RG0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11209_12 : ~halts (TM_from_str "1RB1RD_0LC---_0LE1LD_1LB0LC_1RE1RF_1LE0RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11209_13 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0LD_1RE1LC_1RA1RF_1RG0RC_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11209_14 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0LD_1RE1LC_1RA1RF_1RG0RC_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
