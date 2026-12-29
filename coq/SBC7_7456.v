(* SBC7_7456.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7456) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7456_00 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LE1RD_0RC1LF_0LA0RG_0LE0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_1RE1LD_0LC1RF_0RA0LG_0RE0LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7456_01 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LF1RD_0RE1LD_0RC0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_1RF1LD_0LE1RD_0LC0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7456_02 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LF1RD_0RE1LE_0RC0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_1RF1LD_0LE1RE_0LC0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7456_03 : ~halts (TM_from_str "1RB1LC_0LC1RD_1LF1RD_0RE1LG_0RC0LF_0LG---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LD_1RF1LD_0LE1RG_0LC0RF_0RG---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7456_04 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RE0LD_0RB0RG_1LA0RF_---1LD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7456_05 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RE0LD_0RB0RG_1LA0RF_---1RD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7456_06 : ~halts (TM_from_str "1RB1LC_0LC1RD_1RE0LD_0RB0RG_1LA0RF_---1RD_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7456_07 : ~halts (TM_from_str "1RB1LC_0LC1RE_---0LD_1RA1LD_1RF0RG_1RG0RD_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7456_08 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_0RB1LA_0RF0RG_1RA0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7456_09 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_0RB1LA_0RF0RG_1RA0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7456_10 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_0RB1LA_0RF0RG_1RA0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7456_11 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LA1RD_0RB1LA_0RF0RG_1RG0RD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7456_12 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD0LD_1RA1LD_0RF0RG_0RC1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7456_13 : ~halts (TM_from_str "1RB1LC_0LC1RE_0RC0LD_1RA1LD_0RF0RG_0RA1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7456_14 : ~halts (TM_from_str "1RB1LC_0LC1RE_0RC0LD_1RA1LD_0RF0RG_0RA1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
