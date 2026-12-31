(* SBC7_9698.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9698) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_9698_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LD0LC_1LA1RB_0RF1LE_1LG0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0RD0RC_1RA1LB_0LF1RE_1RG0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9698_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LD0LC_1LA1RB_0RF1RA_1LG0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0RD0RC_1RA1LB_0LF1LA_1RG0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9698_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LG0RD_1RE0RB_1RF1RC_1LA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9698_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LG0RD_1RE0RB_1RF1RC_1LA0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9698_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LG0RD_1RE0RB_1RF1RC_1LA0LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9698_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RD1LB_1LA1RB_1LD1RE_0LA0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0LD1RB_1RA1LB_1RD1LE_0RA0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9698_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RE1LD_1LE0LG_1RF0LA_1LE0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0LE1RD_1RE0RG_1LF0RA_1RE0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9698_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RF0LD_1LE---_0RA0LB_1RG0RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0LF0RD_1RE---_0LA0RB_1LG0LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9698_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RF0LD_1LE---_1RA0LB_1LD1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0LF0RD_1RE---_1LA0RB_1RD1LG_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9698_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RG0RD_1RE0RB_1RF1RC_1LA0LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9698_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LB0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RB0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9698_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LB1RG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RB1LG_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9698_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LB1RG_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RB1LG_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9698_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LD0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RD0LG_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9698_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LD0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RD0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.
