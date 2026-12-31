(* SBC7_9934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9934_00 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RB_0RE0RE_0LF---_1LG1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9934_01 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RB_0RE1LG_0LF---_1LG1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9934_02 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RB_0RE1LG_0RF---_1LG1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9934_03 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RB_0RE1LG_1LF---_1LG1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_9934_04 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RB_1LC0RE_0LF---_1LG1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9934_05 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RB_1RE0LF_1LD---_0LG1LA_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9934_06 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RB_1RE1RA_1LA0LG_0LE1RF_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9934_07 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD0RG_1RE1RA_1LA0LA_0LE1RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9934_08 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD0RA_1LE1LG_0LA0LC_1LA1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD0LA_1RE1RG_0RA0RC_1RA1LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9934_09 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0RD1LE_0LA0RE_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0LD1RE_0RA0LE_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9934_10 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RG_1RB0LE_---0LA_0LA0LD_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LG_1LB0RE_---0RA_0RA0RD_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9934_11 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RG_1RB0LE_---0LA_0LA0LD_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LG_1LB0RE_---0RA_0RA0RD_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9934_12 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RG_1RB0LE_---0LA_0LA0LD_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LG_1LB0RE_---0RA_0RA0RD_0LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9934_13 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RG_1RB0LE_---0LA_0LA0LD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LG_1LB0RE_---0RA_0RA0RD_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9934_14 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RG_1RB0LE_---0LA_0LA0LD_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LG_1LB0RE_---0RA_0RA0RD_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.
