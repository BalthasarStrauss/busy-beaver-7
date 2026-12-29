(* SBC7_3844.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3844) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3844_00 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE1RG_1RC0RF_1RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3844_01 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE1RG_1RC1RF_1RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3844_02 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RF_1LE1RG_1RE0RF_1RG1LC_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_3844_03 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_0LE0RA_1RG1RF_1LD1RE_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011000 d1a=01 *)
Lemma sbc7_3844_04 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_1RE1LC_1LE0LA_1LC1RC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_1LE1RC_1RE0RA_1RC1LC_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;0;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011000 d1a=01 *)
Lemma sbc7_3844_05 : ~halts (TM_from_str "1RB0LF_0RC---_0LD0RG_1RE1LC_1LE0LA_1RC1RC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD0LG_1LE1RC_1RE0RA_1LC1LC_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;0;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3844_06 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RD_0RE0LA_1LF0RF_0LG1LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3844_07 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RD_1RE0LG_1LA0LG_1RB1LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD1LD_1LE0RG_1RA0RG_1LB1RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3844_08 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RD_1RE0LG_1LA0LG_1RB1LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0RD1LD_1LE0RG_1RA0RG_1LB1RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3844_09 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LA_1LE1LB_0LF1LG_1LG1RC_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RA_1RE1RB_0RF1RG_1RG1LC_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3844_10 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LD_1RE0LA_1LF0RC_1LC0LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RD_1LE0RA_1RF0LC_1RC0RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3844_11 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LE_1LE1RA_0RA0LG_1RD1LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_3844_12 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LE_1LE1RA_0RA0LG_1RD1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3844_13 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LG_1LE1RF_0LF0LA_1RC1LE_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101100 d1=100100 d1a=- *)
Lemma sbc7_3844_14 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LG_1RE1RB_1RF1LG_0LA1LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RG_1LE1LB_1LF1RG_0RA1RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
