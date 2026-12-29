(* SBC7_1577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RC1RD_0LA0RE_1RF1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1577_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RC1RD_0LA0RE_1RF1RD_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RC1RD_0LA0RE_1RF1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RC1RD_0LA0RE_1RF1RG_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1577_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE0LD_0RC0LG_1RF1LE_1LD0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_0LE0RD_0LC0RG_1LF1RE_1RD0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_0LA0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1577_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_0LA0RE_1RF1RD_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1577_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_0LD0RE_1RF0LB_1RB0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1577_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_0LF0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_0RE0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_1LA0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_1LF0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1577_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RE1RD_1LG0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1577_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1577_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1RG0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
