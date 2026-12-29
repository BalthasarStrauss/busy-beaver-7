(* SBC7_6005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_0RE0LC_1RA0LF_1LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_0LE0RC_1LA0RF_1RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_0RE0LC_1RA0LF_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_0LE0RC_1LA0RF_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_0RE0LC_1RA0LF_1LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_0LE0RC_1LA0RF_1RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_0RE0LC_1RA0LF_1LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_0LE0RC_1LA0RF_1RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_0RE0LC_1RA0LF_1LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_0LE0RC_1LA0RF_1RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_1LE0LC_1RA0LF_1LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_1RE0RC_1LA0RF_1RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_06 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_1LE0LC_1RA0LF_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_1RE0RC_1LA0RF_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_07 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LA1LD_1LE0LC_1RA0LF_1LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RA1RD_1RE0RC_1LA0RF_1RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6005_08 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LE1LD_0RA0RG_1RF0LB_1RD0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LF1LD_0RE0LC_1RA0LF_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RF1RD_0LE0RC_1LA0RF_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LF1LD_0RE0LC_1RA0LF_1LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RF1RD_0LE0RC_1LA0RF_1RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LF1LD_0RE0LC_1RA0LF_1LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RF1RD_0LE0RC_1LA0RF_1RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LG1LD_1RA0LC_0LD0RF_0RG---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RG1RD_1LA0RC_0RD0LF_0LG---_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6005_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LG1LD_1RA0LC_1LA0RF_0RG---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RG1RD_1LA0RC_1RA0LF_0LG---_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6005_14 : ~halts (TM_from_str "1RB0RE_1LC1RC_---0RD_1RA0LE_1LF1RG_1LD0LF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_---0LD_1LA0RE_1RF1LG_1RD0RF_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
