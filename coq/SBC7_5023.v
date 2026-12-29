(* SBC7_5023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5023_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_0RC1LD_1LE0LD_0LF0LG_1RA1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_0LC1RD_1RE0RD_0RF0RG_1LA1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5023_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LB_1LE0LF_1RA0LG_0RD1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RB_1RE0RF_1LA0RG_0LD1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_05 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_06 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_09 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5023_10 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0RD_0RB0LB_1RA0RD_0RC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5023_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE1LD_1LE0LD_0LF0LG_1RA1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE1RD_1RE0RD_0RF0RG_1LA1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5023_12 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0LD_0LE1LD_1RA1RF_1RC0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5023_13 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RB0LD_1LE0RA_1LC0LG_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1LB0RD_1RE0LA_1RC0RG_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5023_14 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RB0LD_1LE0RC_1LC0LG_0LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LF_1LB0RD_1RE0LC_1RC0RG_0RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
