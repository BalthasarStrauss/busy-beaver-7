(* SBC7_11922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11922_00 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LA1LD_1RE0LC_1LB1RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_11922_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LB_1LA0LF_1RF0RF_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_02 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA0LB_1RF0RG_0RD---_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_03 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_04 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LG0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_05 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LG0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_06 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LG0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_07 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LG0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_08 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LG0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_09 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0RG0RB_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_10 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0RG0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11922_11 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_1RG0RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11922_12 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RE0RD_1LB---_0LF0RA_1LG0RC_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11922_13 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RE0RD_1LE---_0LF0RA_1LG0RC_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_11922_14 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RF1LD_0LE0LC_1RA0RG_1LD0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;0] 15000%N. Qed.
