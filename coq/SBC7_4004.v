(* SBC7_4004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4004_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1LA_1RC1RF_1LA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1LA_1RC1RF_1LA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1LA_1RC1RG_1LA1RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4004_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1LA_1RC1RG_1LA1RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4004_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1LA_1RC1RG_1LA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1RE_1RC1RF_1LA1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1RE_1RC1RG_1LA1LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0RB1RE_1RC1RG_1LA1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4004_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB0RC_0LG1RB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB0LC_0RG1LB_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB1LC_0LG0RD_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB1RC_0RG0LD_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB1LC_0LG0RE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB1RC_0RG0LE_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB1LC_0LG0RF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB1RC_0RG0LF_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB1LC_0LG1RB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB1RC_0RG1LB_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB1LC_0LG1RB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB1RC_0RG1LB_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4004_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LB0LD_1LA---_1RB1LC_0LG1RB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RB0RD_1RA---_1LB1RC_0RG1LB_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
