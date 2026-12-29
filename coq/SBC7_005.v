(* SBC7_005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_005_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RA_1RB1LF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LA_1LB1RF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_005_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RB1LF_1RF1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LB1RF_1LF1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_005_02 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1LE_0LE0RE_1RG1LF_0LB1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1RE_0RE0LE_1LG1RF_0RB1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_005_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB1LA_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB1RA_1LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_005_04 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RA_1RG1LF_0LB1LA_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE0LA_1LG1RF_0RB1RA_0LC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_005_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RE_1RB1LF_0LB1LA_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LG_0RE0LE_1LB1RF_0RB1RA_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_005_06 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_1LG0LF_1LE0LA_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_005_07 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RG_1RE0RB_1LF0RC_1LG0RB_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_005_08 : ~halts (TM_from_str "1RB---_0RC0LE_0RD1RC_1LE1RB_0LF1LE_1LG0LA_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_005_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_1LC0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_1RC0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_005_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LG1LA_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RG1RA_0LF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_005_11 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0LG_1RB1LC_1RD0RE_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0RG_1LB1RC_1LD0LE_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_005_12 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RF1LC_0RC0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LF1RC_0LC0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_005_13 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE1RG_1RF1LC_0RC0RA_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE1LG_1LF1RC_0LC0LA_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_005_14 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_1RE0RC_1LF1RE_0LG1LB_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_1LE0LC_1RF1LE_0RG1RB_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
