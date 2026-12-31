(* SBC7_12241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12241_00 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RD1LB_1LE0RF_0LC1LC_---0RA_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_12241_01 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RD1LB_1LE0RF_0RC1LC_---0RA_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12241_02 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RE0LD_1LC0RF_1LD0RA_1LG0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12241_03 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RE1LD_0LB1LD_0RF0RE_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12241_04 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RE1LD_0LB1LG_0RF0RE_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12241_05 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RE1LD_1LE1LA_1RF1RA_1LD0RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12241_06 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1LD_0LE0LE_1LA0LB_0RG1LD_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LF_---1RD_0RE0RE_1RA0RB_0LG1RD_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12241_07 : ~halts (TM_from_str "1RB1RG_0LC1RF_---1RD_1LE1RE_1LA0LD_0RG0LB_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12241_08 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LA1LD_1RE0LC_1LB1RA_1RA---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12241_09 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LA1LD_1RE0LC_1LB1RA_1RA---_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12241_10 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LA1LD_1RE1LC_---1RF_1RA0LB_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12241_11 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LE0RD_1LB0RF_1RD0RD_1LC0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12241_12 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LE0RD_1LB0RF_1RD0RD_1LC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12241_13 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LE0RD_1LB0RF_1RD1RB_1LC0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12241_14 : ~halts (TM_from_str "1RB1RG_0LC1RF_0LE0RD_1LB0RF_1RD1RB_1LC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
