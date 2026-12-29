(* SBC7_5954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5954_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1LE0LB_0RB0LE_1RA0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5954_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1LE0LB_0RB1LC_1RA0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5954_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1LE0LB_0RB1LC_1RA1RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5954_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1RE1LG_1RB---_1RA1RC_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5954_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1RE1RC_1RB---_1RA0LB_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=101 d1a=101 *)
Lemma sbc7_5954_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RC1LD_1RE1LG_---1RF_1RA0LB_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5954_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD0LD_1LE0LB_1RA1LA_0RE0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5954_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD0LD_1LE0LB_1RA1LA_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5954_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD0LD_1LE0LB_1RA1LA_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5954_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD0LD_1LE0LB_1RA1LA_1RG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5954_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD0LD_1LE0LB_1RA1LA_1RG1LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5954_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE0LD_0LB0LG_1RA1LA_0LC---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LE0RD_0RB0RG_1LA1RA_0RC---_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5954_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE0LD_0LB0LG_1RA1LF_0LC---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LE0RD_0RB0RG_1LA1RF_0RC---_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5954_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE0LD_1LC0LB_0RB1LA_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5954_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE0LD_1LC0LB_0RB1LA_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
