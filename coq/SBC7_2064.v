(* SBC7_2064.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2064) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2064_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_0RE1RA_1RG1RA_0LC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_2064_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1LD0RE_1RD1RA_1LG---_1LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=110110 d1a=1101 *)
Lemma sbc7_2064_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE---_0RA1RB_1RA1LG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_2064_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LG_1LE0RF_1RF1LB_0LB1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD1RG_1RE0LF_1LF1RB_0RB1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2064_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0LE0RA_1LF1LG_0RG0LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0RE0LA_1RF1RG_0LG0RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2064_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RB1LE_1LF0RF_0LD1RG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LB1RE_1RF0LF_0RD1LG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2064_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LB0LG_0RF1RE_1LF1LD_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_1RB0RG_0LF1LE_1RF1RD_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=100110 d1a=- *)
Lemma sbc7_2064_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LB1LA_0RF1RB_1RG0LD_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_1RB1RA_0LF1LB_1LG0RD_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2064_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_1LE0LC_1RF1LF_0LG0RE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_1RE0RC_1LF1RF_0RG0LE_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2064_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RB_1RG0RF_0RA---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LB_1LG0LF_0LA---_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2064_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RB_1RG0RF_0RG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LB_1LG0LF_0LG---_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2064_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RE_1RG0RF_0RA---_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LE_1LG0LF_0LA---_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2064_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RE_1RG0RF_0RA---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LE_1LG0LF_0LA---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2064_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RE_1RG0RF_0RA---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LE_1LG0LF_0LA---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2064_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LA_1LB1RE_1RG0RF_0RA---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD0RA_1RB1LE_1LG0LF_0LA---_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
