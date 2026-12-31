(* SBC7_10553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10553_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0LB0RD_1RA1LE_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101010 d1=100010 d1a=1 *)
Lemma sbc7_10553_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0LB1LC_1LG1RD_0RC---_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_0RB1RC_1RG1LD_0LC---_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0;1;0] [1;0;0;0;1;0] [1;1;1;1;1;1] [1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10553_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0LB1LC_1RA1LE_0RA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10553_03 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0LB1LC_1RA1LE_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10553_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0LB1LC_1RA1LE_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10553_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_1LC1LB_0LA1RC_0RG0LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10553_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_1LC1LB_0LA1RC_0RG0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_10553_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE0LC_0RE0LB_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_10553_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE0LC_0RE0LB_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10553_09 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE0RD_0RE0LB_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10553_10 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE0RD_0RE0LB_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10553_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE1LC_0RE0LB_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10553_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE1LC_0RE0LB_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10553_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE1LC_1RC0LB_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10553_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE1LC_1RC0LB_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
