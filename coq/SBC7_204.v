(* SBC7_204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_204_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RG1RA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_204_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RG1RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_204_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LA0LD_0RE0LG_0RC1LF_1LG0RC_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RA0RD_0LE0RG_0LC1RF_1RG0LC_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_204_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LB_0RE0LE_1RG1LF_1RG0LA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RB_0LE0RE_1LG1RF_1LG0RA_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_204_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_0RE0LG_1LB1LA_1RD0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_0LE0RG_1RB1RA_1LD0LA_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_204_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0RC_0LE1RF_1LF0LC_1RG1RD_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_204_06 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0RC_0LE1RF_1LF0LC_1RG1RD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_204_07 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0RD_1LE0LG_0RB1RC_1RC1RF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_204_08 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RG1RA_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_204_09 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RG1RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_204_10 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RG1RA_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_204_11 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RG1RA_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=1 *)
Lemma sbc7_204_12 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_0RB0RG_0LF0LC_1RG1RA_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_204_13 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_0RB0RA_0RF1LF_0RG1LA_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_204_14 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_0RB0RA_1RB1RF_0RG1LF_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
