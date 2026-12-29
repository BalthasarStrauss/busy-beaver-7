(* SBC7_7750.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7750) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7750_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB0LF_1LE1RB_1LG0RF_---0RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB0RF_1RE1LB_1RG0LF_---0LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0LD1RE_0RF0RB_0RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_02 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0LD1RE_0RF0RB_1RG0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0LD1RE_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_04 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0LD1RE_0RF0RB_1RG0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0LD1RE_0RF0RB_1RG0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_---0LB_0RG0RB_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_0RG0LB_0LB0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_08 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_0RG0LB_0LB0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_0RG0LB_0RE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_10 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_0RG0LB_0RE0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_1RG0LB_0LB0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_1RG0LB_0LB0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_1RG0LB_0LB0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_7750_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE1RF_1RG0LB_0RE0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.
