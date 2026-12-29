(* SBC7_7274.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7274) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7274_00 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LD_1LA0RE_1RF1LC_0RB0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7274_01 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LD_1LA0RF_1RG1LC_1RG---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7274_02 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LF_1LE0RA_0RF1LF_0LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0RF_1RE0LA_0LF1RF_0RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7274_03 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LF_1LE0RA_0RG1LF_0LD0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0RF_1RE0LA_0LG1RF_0RD0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7274_04 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LF_1LE0RA_0RG1LF_0LD0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0RF_1RE0LA_0LG1RF_0RD0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7274_05 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LF_1LE0RA_1RG1LF_0LD0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD0RF_1RE0LA_1LG1RF_0RD0RB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_7274_06 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0RB_1RE1RA_0LF0LB_0LG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7274_07 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1LA_1LB1RF_0LA0LB_0RG0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7274_08 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RG_0RE0RB_1LF0LD_1RC0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7274_09 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RG_0RE0RB_1LF1LF_1RC0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7274_10 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0LC_0LE0RG_1LA0RC_0RG1RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7274_11 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0LC_1RE0RC_1LB0RG_0LG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7274_12 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0LC_1RE0RC_1LB0RG_0LG---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7274_13 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD0LE_1LB0RG_1LA0RC_0RG1RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7274_14 : ~halts (TM_from_str "1RB1LB_0RC0LF_0RD1RC_1LE0LA_1LA0LD_0LG0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_0LD1LC_1RE0RA_1RA0RD_0RG0RA_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
