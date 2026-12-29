(* SBC7_2797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2797_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RB1RD_0RE0LB_1LA1RF_1RG---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101110 d1a=10111 *)
Lemma sbc7_2797_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RC0RD_1LF1LE_0RB0LG_1LG---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_0LC0LD_1RF1RE_0LB0RG_1RG---_1RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_2797_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RG0LD_0LE0LC_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_2797_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA0LD_0RB0LB_0RE0RF_1RG0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_2797_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA0LD_1RD1LB_---0RF_1RA0RG_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2797_05 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_---0LC_1RF1RB_1RG0LG_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2797_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_---0LC_1RF1RB_1RG0LG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_2797_07 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_0LC0LC_0RF---_1RG0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_2797_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_0LC0LC_0RF---_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2797_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_0RG0LC_1RF---_1RG0LG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2797_10 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_1LA0LC_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2797_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_1RB0LC_1RF---_1RG0LG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2797_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LC_1LA1LE_0RF0LB_1RB0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RC_1RA1RE_0LF0RB_1LB0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2797_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LC_1LA1LE_0RF0LB_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RC_1RA1RE_0LF0RB_1LB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2797_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0RD_0LF1LE_0RC0LA_1RE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0LD_0RF1RE_0LC0RA_1LE1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
