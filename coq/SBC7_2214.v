(* SBC7_2214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2214_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_1RA1RD_1RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2214_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_1RA1RE_1RA0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2214_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_1RA1RE_1RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2214_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LC_1RA1RE_1RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_2214_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LD_1RD1LA_1RA1RF_0RE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_2214_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LD_1RD1LA_1RA1RF_0RE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2214_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_0RB1LA_1RF0RA_0LE1RD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2214_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_1LA0RE_1RF---_0RG0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_2214_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_1LA0RE_1RF---_0RG0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2214_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_1RE1LF_0RF0LA_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_1LE1RF_0LF0RA_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2214_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RC_0RB0RG_1RF0RA_0LE1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2214_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RC_0RB1LA_1RF0RA_0LE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2214_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RC_0RB1LA_1RF0RG_0LE1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_2214_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RG_1RC1LE_0RF0LC_0RC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2214_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LC_0LB0RE_1LD1RF_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
