(* SBC7_9936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_9936_00 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD0RB_1RE0LA_0LA0LG_1LE0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9936_01 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD0RB_1RE0LA_1LB0LC_1LG0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_9936_02 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD0RB_1RE0LE_0LA0LC_1LG0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9936_03 : ~halts (TM_from_str "1RB1LF_0RC1RD_0LD1RE_1LC1LF_0RG0RD_0LA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_9936_04 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0LB_0RE0LD_1LF0RG_0LA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9936_05 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RB_0LD0RE_1RF---_1RC0LG_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9936_06 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RF_0RE1RD_1LC---_0LA0LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LF_0LE1LD_1RC---_0RA0RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_9936_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LA_0RE0LD_1LF0RG_0LA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9936_08 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE1RD_1LC---_0LA0LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE1LD_1RC---_0RA0RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9936_09 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE1RD_1LC---_0LA0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE1LD_1RC---_0RA0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9936_10 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE1RD_1LC---_0LA0LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE1LD_1RC---_0RA0RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_9936_11 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LB1LA_0RE0LD_1LF0RG_0LA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_9936_12 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LC1RB_0LA1LE_0LA0LD_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RC1LB_0RA1RE_0RA0RD_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_9936_13 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LC1RB_0RD1LE_0LA0LD_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RC1LB_0LD1RE_0RA0RD_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_9936_14 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LC1RB_0RG1LE_0LA0LD_1LD0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RC1LB_0LG1RE_0RA0RD_1RD0LC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
