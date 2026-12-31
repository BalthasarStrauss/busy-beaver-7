(* SBC7_10122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10122_00 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RD_1RE0RB_0LA0LA_0LC1LA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10122_01 : ~halts (TM_from_str "1RB1LG_0LB0LC_0LD1RE_1LA1RB_0RF---_0RG0RD_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_0RD1LE_1RA1LB_0LF---_0LG0LD_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10122_02 : ~halts (TM_from_str "1RB1LG_0LB0LC_0LD1RE_1LA1RB_0RF---_0RG1LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_0RD1LE_1RA1LB_0LF---_0LG1RF_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10122_03 : ~halts (TM_from_str "1RB1LG_0LB0LC_0LD1RE_1LA1RB_0RF---_0RG1RA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_0RD1LE_1RA1LB_0LF---_0LG1LA_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10122_04 : ~halts (TM_from_str "1RB1LG_0LB0LC_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_10122_05 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1LE_0RE0LA_1LF0RF_0LC1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0RC_1LD1RE_0LE0RA_1RF0LF_0RC1LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10122_06 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10122_07 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1LG_0RE---_0RF0RD_1RG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=010111 d1a=- *)
Lemma sbc7_10122_08 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1LG_1RE---_1RF0RA_1LA0RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=010111 d1a=- *)
Lemma sbc7_10122_09 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1LG_1RE---_1RF0RA_1LC0RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_10122_10 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1RG_0RE---_0RF0RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10122_11 : ~halts (TM_from_str "1RB1LG_0LB0LC_1RD1RG_0RE---_0RF0RD_1RG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10122_12 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD---_1RE0LE_0LF0RG_1LD1RF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10122_13 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD1LB_1LE0RF_0LF0LE_1LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_0LD1RB_1RE0LF_0RF0RE_1RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10122_14 : ~halts (TM_from_str "1RB1LG_0LB0RC_0RD1LB_1LE0RF_0LF0LE_1LA1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_0LD1RB_1RE0LF_0RF0RE_1RA1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
