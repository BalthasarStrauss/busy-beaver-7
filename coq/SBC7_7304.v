(* SBC7_7304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7304_00 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LA_1RE1RD_1LA0RF_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7304_01 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LA_1RE1RD_1LA0RF_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7304_02 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LA_1RE1RD_1RG0RF_0RD1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_7304_03 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LB_---1RE_0LG0RF_0RC1RG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD1RB_---1LE_0RG0LF_0LC1LG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7304_04 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RG1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7304_05 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RG1LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7304_06 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7304_07 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7304_08 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7304_09 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7304_10 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7304_11 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RE0LD_1LB---_1RF1RE_1LA0RG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7304_12 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RE1LD_1RB---_1RF1RE_1LA0RG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7304_13 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RF0LD_0RE---_1LA0RG_1RE1RF_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7304_14 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RD1RA_1LC0RE_1RF1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
