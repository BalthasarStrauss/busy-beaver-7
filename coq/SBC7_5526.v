(* SBC7_5526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5526_00 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE---_0LA1RF_0RG0RA_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5526_01 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE0LA_1RA1RF_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5526_02 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE0RG_1LG1RF_0RA1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_03 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_0RG0RA_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_04 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_0RG0RA_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_05 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_1RG0RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_06 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_---1RF_0RG0RA_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_07 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_---1RF_0RG0RA_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_08 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_---1RF_0RG0RA_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_09 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_0LG1RF_0RE0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_10 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_0LG1RF_0RE0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_11 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_12 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_13 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1LF_1LG1RF_0RE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5526_14 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_---1RF_0RG0RA_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
