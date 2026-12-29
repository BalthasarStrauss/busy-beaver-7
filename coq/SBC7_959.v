(* SBC7_959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC1LF_1LA1LB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC1RF_1RA1RB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC1LF_1LA1LB_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC1RF_1RA1RB_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC1LF_1LB1LA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC1RF_1RB1RA_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC1LF_1LD1LA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC1RF_1RD1RA_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC1LF_1LD1LA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC1RF_1RD1RA_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0RF0LE_1LC1LF_1LD1LA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_0LF0RE_1RC1RF_1RD1RA_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RG0LE_1LC1LF_1LA0RA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_1LG0RE_1RC1RF_1RA0LA_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_959_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RG0LE_1LC1LF_1LA0RB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_1LG0RE_1RC1RF_1RA0LB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_959_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RB_1RC0LE_1LF0RA_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LB_1LC0RE_1RF0LA_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_959_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RG_0LA0LE_1RB1LF_1LD1RD_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_959_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RG_1LE0LD_1LF1LF_0LG0LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LG_1RE0RD_1RF1RF_0RG0RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_959_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RG0LE_1LB1LF_0LA0LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_0LG0RE_1RB1RF_0RA0RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_959_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_0LE0LE_1LG1RF_0RD0RA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_959_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0LC_0RG0RA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_959_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0LC_0RG0RA_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
