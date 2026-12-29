(* SBC7_7133.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7133) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7133_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LE1RA_1LF0RB_0LG1RB_0RD0RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7133_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LF0RA_0RE---_1RF0RG_1RG0LG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7133_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG0RA_0LD0RE_0RF---_1RC0LC_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7133_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1LA_0RF0RE_0RD1RD_0RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7133_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1LA_0RF0RE_0RD1RD_0RG0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7133_05 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1LA_0RG0RE_0RF1RD_0RD0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7133_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1LA_0RG0RE_0RF1RD_1LE0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7133_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1RA_0RG0RE_0RF1RD_0RD0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7133_08 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1RA_0RG0RE_0RF1RD_0RD0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7133_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RA0LB_1RE0RB_1RF0LF_1RG1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7133_10 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1LA_0RB0LE_1RF0LC_1RG---_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7133_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1LA_1RF0LE_0LC0RB_1RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7133_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1LA_1RF0LE_0LC0RB_1RG---_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7133_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1LA_1RF0LE_0LC0RB_1RG---_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7133_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
