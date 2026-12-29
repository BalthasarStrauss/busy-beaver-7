(* SBC7_3865.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3865) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3865_00 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LB_0LG0RA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RB_0RG0LA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3865_01 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LB_0LG0RA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RB_0RG0LA_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3865_02 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LC_0LG0RA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RC_0RG0LA_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3865_03 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LC_0LG0RA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RC_0RG0LA_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3865_04 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LC_0LG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RC_0RG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3865_05 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG1LC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG1RC_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3865_06 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG1LC_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG1RC_0LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3865_07 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG1LC_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG1RC_0LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3865_08 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA---_1LG1LE_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA---_1RG1RE_0LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3865_09 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD1LE_0LA1LE_1LE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD1RE_0RA1RE_1RE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3865_10 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LB1LD_0RE0RD_1RA1RF_1RC0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3865_11 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD0LG_0LE0LE_1RA1LC_1RG0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD0RG_0RE0RE_1LA1RC_1LG0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3865_12 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD0RD_0LE1RB_0RF1LC_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD0LD_0RE1LB_0LF1RC_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3865_13 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD0RD_0LE1RB_0RF1RF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD0LD_0RE1LB_0LF1LF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3865_14 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD0RD_0LE1RB_1RB0RF_0LG---_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_1RD0LD_0RE1LB_1LB0LF_0RG---_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
