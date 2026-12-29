(* SBC7_3534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_00 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RG0RD_---1LE_0LF0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LG0LD_---1RE_0RF0LF_1LC1RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_01 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LA0LD_1RA1LF_0LD0RD_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RA0RD_1LA1RF_0RD0LD_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_02 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LC0LD_1RA1LF_0LD0RD_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RC0RD_1LA1RF_0RD0LD_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_03 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD0LD_1RA1LF_0LD0RD_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD0RD_1LA1RF_0RD0LD_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_04 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD0LD_1RA1LF_0LD0RD_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD0RD_1LA1RF_0RD0LD_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3534_05 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LD0RD_0LA1LE_0LF0RF_1RA0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RD0LD_0RA1RE_0RF0LF_1LA0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_06 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LF0LD_1RA1LF_0LD0RD_0LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RF0RD_1LA1RF_0RD0LD_0RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_07 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LF0LD_1RA1LG_0LD0RF_1RA---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RF0RD_1LA1RG_0RD0LF_1LA---_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3534_08 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA0RF_0LD0RD_0LC---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA0LF_0RD0LD_0RC---_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_09 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA1LF_0LD0RD_0LA0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA1RF_0RD0LD_0RA0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_10 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA1LF_0LD0RD_0LA1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA1RF_0RD0LD_0RA1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_11 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA1LF_0LD0RD_0LA1LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA1RF_0RD0LD_0RA1RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_12 : ~halts (TM_from_str "1RB0LE_1LC0LE_1LG0LD_1RA1LF_0LD0RD_0LA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1RG0RD_1LA1RF_0RD0LD_0RA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_13 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RA0LD_1RA1LF_0LD0RC_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1LA0RD_1LA1RF_0RD0LC_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3534_14 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RA0LD_1RA1LF_0LD0RC_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_1LA0RD_1LA1RF_0RD0LC_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
