(* SBC7_1979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1979_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1RE1RG_0LF1LF_1RD1LF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1979_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1RE1RG_1RF1LE_1LC1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1979_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_0RE1RE_0RA1RF_0LG0RD_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE0LF_1RA1RF_0RD0RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE0LF_1RA1RF_0RE0RG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE0LG_0LA1RF_0RE0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE0LG_1RA1RF_0RE0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1LA_0LA1RF_0RE0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1LA_0RF1RF_1RA0RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1LA_1LC1RF_0RE0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1LA_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1979_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1LA_1RA1RF_0RE0RG_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1979_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1RF_1RA0RD_0LC0RG_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1979_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1RF_1RA0RD_0LE0RG_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1979_14 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1RF_1RA0RD_1LC0RG_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.
