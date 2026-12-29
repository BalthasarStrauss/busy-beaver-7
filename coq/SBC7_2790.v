(* SBC7_2790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2790_00 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1LC_0LD0LD_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2790_01 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1LC_0LD0RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2790_02 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1LC_0LD0RF_0RG---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_2790_03 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1LC_0LD0RF_0RG---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2790_04 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1LC_0LD1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2790_05 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1LC_0LD1RB_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2790_06 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1LC_1RC0LD_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_2790_07 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RA_1RF1RC_0LD1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2790_08 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LF1RA_0RE1RE_0LF0RG_1RG1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_2790_09 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RD1LC_0RA1LE_0LD1LF_0LA0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LD_0LD1RC_0LA1RE_0RD1RF_0RA0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2790_10 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RE0RB_1RE0LF_1LA0RG_1LD0LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2790_11 : ~halts (TM_from_str "1RB0LD_1LC1RD_0RF0LD_0RE0LB_1RF---_1RG0LG_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2790_12 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA0LB_1LE1LE_0LC1LF_---1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LD_1RA0RB_1RE1RE_0RC1RF_---1LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2790_13 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LA0RD_1RF0LE_1LA1LD_1RC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2790_14 : ~halts (TM_from_str "1RB0LD_1LC1RD_1RC1LA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
