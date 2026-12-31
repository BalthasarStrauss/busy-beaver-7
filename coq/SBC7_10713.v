(* SBC7_10713.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10713) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10713_00 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10713_01 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10713_02 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10713_03 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10713_04 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10713_05 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10713_06 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1RF_1RA0LE_0RA1LD_0RD0LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10713_07 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LA0LB_1LB0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10713_08 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LA0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_10713_09 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LA0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10713_10 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10713_11 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10713_12 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LB0LB_1LE1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10713_13 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LG0LB_1LE0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10713_14 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD0RG_1LE0RA_0LG0LB_1LE0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
