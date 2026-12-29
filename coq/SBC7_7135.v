(* SBC7_7135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7135_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1RA_0RF0RE_0RD1RD_0RG0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7135_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1RA_0RF0RE_0RD1RD_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7135_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1RA_0RF0RE_0RD1RD_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7135_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LE1LD_0LC0RF_1LF0LG_0RA0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_1RE1RD_0RC0LF_1RF0RG_0LA0RD_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7135_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LE1LD_0LC0RF_1LF1LG_0RA0LD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_1RE1RD_0RC0LF_1RF1RG_0LA0RD_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7135_05 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LE1RA_0RG0RE_0RF1RD_0RD0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7135_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF1LA_0RE1RE_0RF0RB_1LB0RG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7135_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF1RA_0RE1RE_0RF0RB_1LB0RG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7135_08 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA0LB_0RE0RA_0RF0LB_1LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7135_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA0LB_0RE0RA_0RF0LF_1LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7135_10 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA0LD_0LE0RB_1LC0RF_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7135_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA0LD_0LE0RB_1LC0RF_0RG---_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7135_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA0LD_0LE0RB_1LC0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7135_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA0LD_0LE0RB_1LC0RF_0RG---_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7135_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA0LD_0LE0RB_1LC0RF_0RG---_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
