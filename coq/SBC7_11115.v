(* SBC7_11115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11115_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LD0LD_1LE0RF_1LF0LG_1RB0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RD0RD_1RE0LF_1RF0RG_1LB0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11115_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LD0LD_1LE0RF_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RD0RD_1RE0LF_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11115_02 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LD0LD_1LE0RF_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RD0RD_1RE0LF_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11115_03 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LD1LC_1RD1RE_0RG0RF_1RB0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11115_04 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LD1LC_1RD1RE_1RG0RF_1RB0RD_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11115_05 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LE1LD_0RD0LE_1LF0RA_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RE1RD_0LD0RE_1RF0LA_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11115_06 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF0LD_1LE0LC_1LC1LF_1RC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF0RD_1RE0RC_1RC1RF_1LC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11115_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF0LD_1LE0RB_1LA0LG_1LE0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF0RD_1RE0LB_1RA0RG_1RE0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11115_08 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF0LD_1LE1RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF0RD_1RE1LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11115_09 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1RA0LE_1LC1LE_1LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1LA0RE_1RC1RE_1RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11115_10 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1RA0LE_1LC1LE_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1LA0RE_1RC1RE_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11115_11 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1RA0LE_1LC1LE_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1LA0RE_1RC1RE_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11115_12 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1RA0LE_1LC1LE_1LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1LA0RE_1RC1RE_1RG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11115_13 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1RA0LE_1LC1LE_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1LA0RE_1RC1RE_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11115_14 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1RA0LE_1LC1LE_1RC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1LA0RE_1RC1RE_1LC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
