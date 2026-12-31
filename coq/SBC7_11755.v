(* SBC7_11755.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11755) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11755_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA1LD_1LE1LG_0LB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA1RD_1RE1RG_0RB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11755_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_0LE1LG_0RB---_1RA1RC_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11755_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LD_0RB0RG_1RA0LB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11755_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LD_0RB0RG_1RA0LB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11755_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LD_0RB0RG_1RA0LB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11755_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LG_0RB---_1RA0LB_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11755_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LG_0RB---_1RA0LB_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11755_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LG_0RB---_1RA1LG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11755_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LG_0RB---_1RA1RC_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11755_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RC0LD_1LE1LC_1RB1RG_1RA0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11755_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RC0LD_1LE1LC_1RB1RG_1RA0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11755_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RC0LD_1LE1LC_1RB1RG_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11755_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RC0LD_1LE1LC_1RB1RG_1RA1RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11755_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_0LE1LE_1RA0RF_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11755_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_0LE1LE_1RA0RF_1RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
