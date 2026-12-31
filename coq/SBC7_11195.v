(* SBC7_11195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11195_00 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1LA_0LB---_0LG0RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1RA_0RB---_0RG0LA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11195_01 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1LA_1LB0LG_0LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1RA_1RB0RG_0RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11195_02 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1LD_1LB0LC_0LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1RD_1RB0RC_0RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11195_03 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1LD_1LB0LG_0LE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1RD_1RB0RG_0RE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11195_04 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1LD_1LB1LE_0LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1RD_1RB1RE_0RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11195_05 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1LD_1LB1LG_0LE0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1RD_1RB1RG_0RE0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11195_06 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1RC_0LB---_0LG0RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1LC_0RB---_0RG0LA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11195_07 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1RC_1LB0LG_0LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1LC_1RB0RG_0RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11195_08 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RA_1LE1RC_1LB0LG_0LE0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LA_1RE1LC_1RB0RG_0RE0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11195_09 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RC_1LE1LA_0LB---_0LG0RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LC_1RE1RA_0RB---_0RG0LA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11195_10 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0RC_1LE1RC_0LB---_0LG0RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0LC_1RE1LC_0RB---_0RG0LA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11195_11 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD1LF_1LE1LA_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD1RF_1RE1RA_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11195_12 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD1LF_1LE1LB_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD1RF_1RE1RB_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11195_13 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD1LF_1LE1RC_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD1RF_1RE1LC_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11195_14 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD1RE_1LE1RC_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD1LE_1RE1LC_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
