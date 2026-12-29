(* SBC7_843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_843_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1LC0RE_1RF0LG_0RB0RA_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_843_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1LC0RE_1RF0LG_0RB0RA_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1111 d1=1101 d1a=- *)
Lemma sbc7_843_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1LE0RA_1RF0LG_0RB1RA_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_843_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1RA1LC_1RF0LG_0RB0RA_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_843_04 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1RA1LE_1RF0LG_0RB0RA_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_843_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0RD_0RF0LB_1RF0RG_0RB0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_843_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0RD_0RG0LB_1RF0LG_0RB0LC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_843_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0RD_0RG0LC_1RF0LG_0RB0LC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_843_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0RD_1RF1RC_0RG0LF_0RB0LA_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_843_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1RD_1LE1RD_0LG0LF_1LE0RB_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RE1LD_1RE1LD_0RG0RF_1RE0LB_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_843_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0LA1LE_0RB0LC_1LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0RA1RE_0LB0RC_1RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_843_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0LA1LE_0RB0LC_1RE1LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0RA1RE_0LB0RC_1LE1RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_843_12 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0LA1RE_0RB0LC_1LD1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0RA1LE_0LB0RC_1RD1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_843_13 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0LA1RE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0RA1LE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_843_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0LA1RE_0RB0LC_1RE1LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0RA1LE_0LB0RC_1LE1RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
