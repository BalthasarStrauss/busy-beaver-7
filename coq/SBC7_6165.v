(* SBC7_6165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6165_00 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RA_0RE1LC_1LF0LB_0LG0LF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LA_0LE1RC_1RF0RB_0RG0RF_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_01 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LA_1LE0RG_0LA0LE_0LC0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_02 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LA_1LE0RG_0LA0LE_0LC0RC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6165_03 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LA_1LE0RG_1RF0LE_1LD0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6165_04 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LG_0RE0LF_1LF0RF_0LC0LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RG_0LE0RF_1RF0LF_0RC0RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_6165_05 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LG_1RE0RA_1RF0LG_0LE0RB_1LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_06 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RF_1RE0RD_0LA0LF_1LG0RB_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_07 : ~halts (TM_from_str "1RB0RF_0RC0LA_0LD1RB_1RE0LG_1LE0LF_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_0RD1LB_1LE0RG_1RE0RF_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=101110 d1a=1011 *)
Lemma sbc7_6165_08 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD---_1LE1LF_0LF0LD_1RG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD---_1RE1RF_0RF0RD_1LG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_09 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0LG_0LE0LE_1LA1LC_1RB---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0RG_0RE0RE_1RA1RC_1LB---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_10 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0LG_0LE0LE_1LA1LC_1RB---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0RG_0RE0RE_1RA1RC_1LB---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_11 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0LG_0LE0LE_1LF1LC_1RB---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0RG_0RE0RE_1RF1RC_1LB---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6165_12 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0LG_0LE0LE_1LF1LC_1RB---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0RG_0RE0RE_1RF1RC_1LB---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6165_13 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0RA_0LE1LG_0RA0LF_1RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0LA_0RE1RG_0LA0RF_1LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6165_14 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0RA_1LE---_0LF0LB_1RG0LC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0LA_1RE---_0RF0RB_1LG0RC_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
