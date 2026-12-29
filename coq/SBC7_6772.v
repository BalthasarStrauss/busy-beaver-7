(* SBC7_6772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6772_00 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RB0LD_1LE---_1LB0LF_1RA0RF_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LB0RD_1RE---_1RB0RF_1LA0LF_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6772_01 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_0RA1RC_1LC0LF_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6772_02 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_0RA1RC_1LC0LF_1RG0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6772_03 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_0RA1RC_1LC0LF_1RG1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6772_04 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_1RA1LE_0RC1RF_0LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6772_05 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_1RA1LE_0RC1RF_0RD0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6772_06 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_1RA1LE_0RC1RF_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6772_07 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_1RA1LE_0RC1RF_1LC0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6772_08 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_1RA1LE_0RC1RF_1LG0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6772_09 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RF0LD_1LE1LE_1LB0LF_---0RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_1LF0RD_1RE1RE_1RB0RF_---0LG_1LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_6772_10 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RF0LD_1RA0LB_0RC1RF_1RA0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_6772_11 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RG0LD_0LE0LB_1LA1RF_---0RD_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6772_12 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LA1LD_1LE---_1RF1LF_0LC0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RA1RD_1RE---_1LF1RF_0RC0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6772_13 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LD1LD_0LE0LC_1RF1LB_0RA0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RD1RD_0RE0RC_1LF1RB_0LA0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6772_14 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LD1LD_0LE0LC_1RF1LB_0RA0RB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_0RD1RD_0RE0RC_1LF1RB_0LA0LB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.
