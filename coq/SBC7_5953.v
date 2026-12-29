(* SBC7_5953.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5953) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5953_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1LE0LC_0LF0LB_0RA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_1RE0RC_0RF0RB_0LA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5953_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1LE0LC_0LF0LB_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RD0RC_1RE0RC_0RF0RB_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5953_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1RE1LC_0RB0RA_1LD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5953_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1RE1RB_0RA---_1RG1RA_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5953_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1RE1RB_0RA---_1RG1RA_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_5953_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LD_1RE0LF_1RA0LG_1RE1LD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5953_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_1RE0LB_1RA0RG_0RE0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5953_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_1RE0LB_1RA1RG_0RE0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5953_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_1RE0LB_1RA1RG_0RE0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5953_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_1RE0LB_1RA1RG_0RE0RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5953_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_1RE0LB_1RA1RG_0RE1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_5953_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_1RE0LB_1RA1RG_0RE1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5953_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_1RE0LB_1RA---_0RE1LG_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_5953_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_1RE0LF_1RA0LG_1RE1LD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_5953_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1LE0LB_0RB0LB_1RA0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
