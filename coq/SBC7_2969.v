(* SBC7_2969.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2969) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_2969_00 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA1RG_0LG0RE_0RF---_0RC1RE_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2969_01 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB---_0LE1LA_1RE1RF_0RG0RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2969_02 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB---_0LE1LA_1RE1RF_0RG1RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2969_03 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RE_1LB1RF_1RD---_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2969_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RE_1LB1RF_1RD0RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_2969_05 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RE_1LB1RF_1RD0RG_0RA0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_2969_06 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB0RE_1LB1RF_1RD1RG_0RA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2969_07 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB1LE_1LC0LB_---0RF_0RG1RF_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RB1RE_1RC0RB_---0LF_0LG1LF_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2969_08 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB1LE_1LC0LB_---0RF_0RG1RF_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RB1RE_1RC0RB_---0LF_0LG1LF_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2969_09 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LB1LG_1LE0LB_0RF1RE_1LC1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RA_1RB1RG_1RE0RB_0LF1LE_1RC1RF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2969_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD---_0LE1LA_1RE1RF_0RG0RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2969_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD---_0LE1LA_1RE1RF_0RG1RB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_2969_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RE_1RF1LC_0RG0LC_---1RA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_2969_13 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RE_1RF1LC_0RG0LC_---1RA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2969_14 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD---_1LE1RF_1RG1LA_0RA0RE_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
