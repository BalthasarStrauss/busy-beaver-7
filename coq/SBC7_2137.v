(* SBC7_2137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RB0LF_1RB0RD_1LC0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LB0RF_1LB0LD_1RC0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RB0LF_1RB0RD_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LB0RF_1LB0LD_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RB0LF_1RB0RE_1LC0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LB0RF_1LB0LE_1RC0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RB0LF_1RB0RE_1LC0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LB0RF_1LB0LE_1RC0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RB0LF_1RB0RE_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LB0RF_1LB0LE_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RE0LF_1RB0RE_1LC0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LE0RF_1LB0LE_1RC0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RE0LF_1RB0RE_1LC0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LE0RF_1LB0LE_1RC0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RG_1RE0LF_1RB0RE_1LC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LG_1LE0RF_1LB0LE_1RC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_2137_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RC0LD_1LC1LB_1LC1RF_1RG---_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LC0RD_1RC1RB_1RC1LF_1LG---_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2137_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RC1LD_1LA1LD_1RA1RF_1RB0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2137_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD---_1LB0LF_1LF1RB_1RG1LD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD---_1RB0RF_1RF1LB_1LG1RD_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2137_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD---_1LB0LG_0RF1RE_1LF1LD_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD---_1RB0RG_0LF1LE_1RF1RD_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2137_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LB_0LD1LA_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2137_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LB_0LD1LA_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2137_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LB_0LD1LA_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
