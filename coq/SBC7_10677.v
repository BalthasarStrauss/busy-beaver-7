(* SBC7_10677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10677_00 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RE0LD_1LB0RC_0LA0RF_1RE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_1LE0RD_1RB0LC_0RA0LF_1LE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10677_01 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RE0LD_1LB0RF_0LA0RF_1RE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_1LE0RD_1RB0LF_0RA0LF_1LE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10677_02 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RE0LD_1LB0RF_0LA0RF_1RE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_1LE0RD_1RB0LF_0RA0LF_1LE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_03 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_04 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_05 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_0LF1LE_1LD0LD_1LG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_0RF1RE_1RD0RD_1RG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_06 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_0LF1LE_1LD0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_0RF1RE_1RD0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_07 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_0LF1LE_1LD0LD_1RD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_0RF1RE_1RD0RD_1LD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_08 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_1LF1LE_1LD0LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_09 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_1LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_10 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_1LF1LE_1LD0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_1RF1RE_1RD0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10677_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RD0LC_0RE1RF_0LF0RD_0LG---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10677_12 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF0LD_1LE0RG_0LC0LF_0RD---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1LF0RD_1RE0LG_0RC0RF_0LD---_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10677_13 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF1LD_1LE0RG_0LC0LF_0RD---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1LF1RD_1RE0LG_0RC0RF_0LD---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10677_14 : ~halts (TM_from_str "1RB1RB_1LC0RB_0RA0LD_1LE1RG_1RB0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_0LA0RD_1RE1LG_1LB0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
