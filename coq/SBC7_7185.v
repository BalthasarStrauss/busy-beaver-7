(* SBC7_7185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7185_00 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_0LC1RA_0RG0RF_0RE1RE_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7185_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_1LE1LA_0RG0RF_0RE1RE_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7185_02 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RA_1LE0LD_0LF0LG_1LA0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LA_1RE0RD_0RF0RG_1RA0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7185_03 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7185_04 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_1LD0LA_1RF0RB_0LG0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_05 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RC_1LD0LA_1RF0RB_1LG0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0LC0LA_0RD0RB_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0LC0LA_0RD0RB_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0LC0LA_0RD0RB_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0LC0LA_1RD0RB_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0LG0LA_0RD0RB_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1LF_---0LB_1RF0RB_1RA0LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_12 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LD_1LC1LA_1RF0RB_0RC0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_13 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LE_0LC---_1RG1LF_1LC1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7185_14 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0LE_1LC---_1RG1LF_1LC1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
