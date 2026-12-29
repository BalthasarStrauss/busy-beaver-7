(* SBC7_3627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3627_00 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LC_1LE0RG_1LF1LG_0LB1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RC_1RE0LG_1RF1RG_0RB1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3627_01 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LC_1LE0RG_1LF1LG_0LG1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RC_1RE0LG_1RF1RG_0RG1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3627_02 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LC_1LE0RG_1LF1LG_0RE1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RC_1RE0LG_1RF1RG_0LE1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3627_03 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LC_1LE0RG_1LF1LG_1RE1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RC_1RE0LG_1RF1RG_1LE1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_3627_04 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LD_1RE1RG_1LF1RD_0LA0RA_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3627_05 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LD_1RE1RG_1LF1RE_0LA0RA_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_3627_06 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1LE0RG_1LF1LG_0LA1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RF_1RE0LG_1RF1RG_0RA1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3627_07 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1LE0RG_1LF1LG_0LB1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RF_1RE0LG_1RF1RG_0RB1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3627_08 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1LE0RG_1LF1LG_0LG1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RF_1RE0LG_1RF1RG_0RG1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_3627_09 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1LE0RG_1LF1LG_0RE1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RF_1RE0LG_1RF1RG_0LE1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3627_10 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1LE0RG_1LF1LG_1RE1LD_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD1RF_1RE0LG_1RF1RG_1LE1RD_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3627_11 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1RE1RG_0LC0LC_0LA0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3627_12 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1RE1RG_0LC0LC_0LA0RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3627_13 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1RE1RG_0LC0LC_0LA0RG_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3627_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1RE1RG_0LC0LC_0LA0RG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
