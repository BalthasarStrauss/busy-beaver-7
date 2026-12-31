(* SBC7_9473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=1 *)
Lemma sbc7_9473_00 : ~halts (TM_from_str "1RB1LE_1LC---_1RF0LD_0LE0LF_0LC1LB_0RG0RA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF0RD_0RE0RF_0RC1RB_0LG0LA_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=1 *)
Lemma sbc7_9473_01 : ~halts (TM_from_str "1RB1LE_1LC---_1RF0LD_0LE0RC_0LC1LB_0RG0RA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF0RD_0RE0LC_0RC1RB_0LG0LA_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=1 *)
Lemma sbc7_9473_02 : ~halts (TM_from_str "1RB1LE_1LC---_1RF0LD_1LE0RC_0LC1LB_0RG0RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF0RD_1RE0LC_0RC1RB_0LG0LA_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=1 *)
Lemma sbc7_9473_03 : ~halts (TM_from_str "1RB1LE_1LC---_1RF0LD_1LE1RG_0LC1LB_0RD0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF0RD_1RE1LG_0RC1RB_0LD0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_9473_04 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1LD_0LE0LG_0LC1LB_0RG0RA_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF1RD_0RE0RG_0RC1RB_0LG0LA_0LG1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_9473_05 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1LD_0LE0RG_0LC1LB_0RG0RA_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF1RD_0RE0LG_0RC1RB_0LG0LA_0LG1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_9473_06 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1LD_0LE0RG_0LC1LB_0RG0RA_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_1LF1RD_0RE0LG_0RC1RB_0LG0LA_1LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9473_07 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_0RD0LA_0LC1LC_1RG1RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9473_08 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_0RG0LA_1LC0RD_0RE0LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9473_09 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_0RG0LA_1LC0RD_0RE0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9473_10 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_1RC0LE_1LD1LF_0RA0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9473_11 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_1RC0LE_1LD1LF_0RA0RG_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9473_12 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_1RD0LA_0LC1LC_1RG1RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_9473_13 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_1RE0LA_0LC1LC_1RG0RE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9473_14 : ~halts (TM_from_str "1RB1LE_1LC---_1RF1RD_1RE0LA_0LC1LC_1RG1RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
