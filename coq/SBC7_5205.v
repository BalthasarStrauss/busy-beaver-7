(* SBC7_5205.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5205) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5205_00 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0LD_1LB0RC_0LA1RC_1RD1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5205_01 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0LD_1LB0RC_0LD1RC_1RD1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5205_02 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0LD_1LB0RC_0LD1RC_1RD1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5205_03 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0LD_1LB1LG_0RD1RC_1RA1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5205_04 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF1LD_0LB---_1RG1LC_1LB1RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LF1RD_0RB---_1LG1RC_1RB1LG_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_5205_05 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF1LD_0LB---_1RG1LC_1RB1RG_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LF1RD_0RB---_1LG1RC_1LB1LG_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5205_06 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RG0LD_1LB0RC_0RD1RF_0RG---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5205_07 : ~halts (TM_from_str "1RB0RC_1LA0LE_1LE1RD_0RC1LA_0LF1RG_1RD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1RE1LD_0LC1RA_0RF1LG_1LD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5205_08 : ~halts (TM_from_str "1RB0RC_1LA0LE_1LF0RD_0LB---_0RG1LF_1RG0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5205_09 : ~halts (TM_from_str "1RB0RC_1LA0LE_1LF0RD_0LB---_0RG1LF_1RG0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5205_10 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RA1RD_1LB1RB_1LF0RA_0LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_1LA1LD_1RB1LB_1RF0LA_0RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5205_11 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RD0LC_0LE---_0RG1LF_1RG0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5205_12 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF0RD_0LE1RA_0LF1LE_1RG1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5205_13 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF0RD_1LA1RA_0LF1LE_1RG1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5205_14 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RF0RD_1LB1RA_0LF1LE_1RG1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
