(* SBC7_1580.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1580) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD0LC_1RE0RG_0RD0RF_0RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD0LC_1RE0RG_0RD1RF_1RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LC_0RA1RE_0LF0RD_0RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LC_0RF1RE_1RG0RD_---1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LC_1RA1RE_1RF0RD_0RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LC_1RF1RE_1RG0RD_---0LB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LC_1RF1RE_1RG0RD_---0LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LC_1RF1RE_1RG0RD_---0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD1LC_1RF1RE_1RG0RD_---0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1580_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RF0RD_0LE1LD_0RC0LG_1LE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_1LF0LD_0RE1RD_0LC0RG_1RE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_1580_10 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD---_1LF0RE_1LD1RG_1RE1LD_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_11 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD---_1RE1LD_0RA0RF_1RE1LG_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_12 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD---_1RE1LD_0RA1RF_0LG0RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_13 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD---_1RE1LD_0RA1RF_0LG0RE_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1580_14 : ~halts (TM_from_str "1RB0LB_1LA1RC_0LD---_1RE1LD_0RA1RF_0LG0RE_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
