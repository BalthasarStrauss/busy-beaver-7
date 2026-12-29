(* SBC7_5986.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5986) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5986_00 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0LC_1RE1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5986_01 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0LC_1RE1RF_0RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5986_02 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0RC_1RE1RF_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5986_03 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0RC_1RE1RF_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5986_04 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0RC_1RE1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5986_05 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_0LC0RC_1RE1RF_0RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5986_06 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_1RC0LC_1RE1RF_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5986_07 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_1RC0LC_1RE1RF_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5986_08 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_1RC0LC_1RE1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5986_09 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LE1LD_1RC0LC_1RE1RF_0RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5986_10 : ~halts (TM_from_str "1RB0RE_1LC1LC_0LF1LD_1RE0RB_0RG0LB_0LD---_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5986_11 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LD0LB_1RA0LB_1RC0RF_1RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5986_12 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LD0LB_1RA1RB_1RC0RF_1RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5986_13 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LE1LD_0RA0RG_1RF0LB_1RD0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_5986_14 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LF1LD_1RA0LB_0LG1RD_---0RG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RC_1RF1RD_1LA0RB_0RG1LD_---0LG_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.
