(* SBC7_1842.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1842) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_00 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD0RG_0RB1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_01 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD0RG_0RB1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_02 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD0RG_0RB1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_03 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD0RG_0RB1LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1842_04 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1842_05 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD1RB_0RB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_06 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD1RG_0RB1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_07 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD1RG_0RB1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_08 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD1RG_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_09 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD1RG_0RB1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1842_10 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1RD_1LA0RF_1RD1RG_0RB1LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1842_11 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LC1LD_0LE0LA_1LA0RF_1RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_1RC1RD_0RE0RA_1RA0LF_1LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1842_12 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LD0LC_1LE1LG_1RF1LA_1RD0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_1RD0RC_1RE1RG_1LF1RA_1LD0LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1842_13 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LD0LC_1LE1LG_1RF1LA_1RD1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_1RD0RC_1RE1RG_1LF1RA_1LD1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1842_14 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LD0RD_1LA---_0RB0RF_1RG0LC_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
