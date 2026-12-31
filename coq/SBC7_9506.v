(* SBC7_9506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9506_00 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RE1LD_1RA---_0LG0LF_1LA1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LE1RD_1LA---_0RG0RF_1RA1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_9506_01 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RF1LD_1LA0LG_0LB0LD_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LF1RD_1RA0RG_0RB0RD_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9506_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RG0LD_1LE---_0LF0RA_0LB0RD_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LG0RD_1RE---_0RF0LA_0RB0LD_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9506_03 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RG0LD_1LE---_0LF0RA_0LB1RD_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LG0RD_1RE---_0RF0LA_0RB1LD_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9506_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RG0LD_1LE---_0LF0RA_0LB1RD_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LC_1LG0RD_1RE---_0RF0LA_0RB1LD_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9506_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0LB_1LF0RC_0LG---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0RB_1RF0LC_0RG---_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9506_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0LG_1LF0RC_0LC---_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0RG_1RF0LC_0RC---_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9506_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0RC_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0LC_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9506_08 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0RC_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0LC_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9506_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0RE_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0LE_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9506_10 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE0RE_1LF0RC_0LG---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE0LE_1RF0LC_0RG---_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9506_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE1LD_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE1RD_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9506_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE1LD_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE1RD_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9506_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE1RA_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE1LA_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9506_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RB_0RE1RA_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LB_0LE1LA_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.
