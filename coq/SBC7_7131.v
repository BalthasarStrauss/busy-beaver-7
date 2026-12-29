(* SBC7_7131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7131_00 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RE1RD_0RC0RB_0RF0LF_1LG---_0LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7131_01 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RE1RD_0RC0RB_0RF0LF_1LG---_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7131_02 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RF1LD_0LE0LB_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LC_0LF1RD_0RE0RB_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_03 : ~halts (TM_from_str "1RB1LA_1LC1RC_1RE0RD_1LA1RC_1RF0LG_0LE---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_04 : ~halts (TM_from_str "1RB1LA_1LC1RC_1RE0RD_1LA1RC_1RF0LG_0RB---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_05 : ~halts (TM_from_str "1RB1LA_1LC1RC_1RE0RD_1LA1RC_1RF0LG_1LE---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_06 : ~halts (TM_from_str "1RB1LA_1LC1RC_1RF0RD_1LA1LE_0RB---_1RE0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7131_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RE0RB_---0RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_08 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_10 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7131_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
