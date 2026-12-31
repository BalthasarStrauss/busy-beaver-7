(* SBC7_10427.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10427) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10427_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_0RF1RE_1LF0RG_---0LA_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10427_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1RB1RE_1LD1LF_---0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110010 d1a=1 *)
Lemma sbc7_10427_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0LG_1LE0RA_1LF---_1LA1LC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_0LD0RG_1RE0LA_1RF---_1RA1RC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110010 d1a=1 *)
Lemma sbc7_10427_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0LG_1LE0RA_1LF---_1LA1RA_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_0LD0RG_1RE0LA_1RF---_1RA1LA_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10427_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0RD_1RE1RA_1RF---_0LA0LA_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10427_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1LB_1RE1RA_1RF0LA_0LE---_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10427_06 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1LB_1RE1RA_1RF0LA_0LE---_0LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10427_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1LB_1RE1RA_1RF0LA_0LE---_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10427_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1LB_1RE1RA_1RF0LA_0LG---_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10427_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1RG_0RE---_1LE0LF_1LA1RD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10427_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1RG_1LC0LE_1LF---_1RB1LD_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10427_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LG_1RC0LE_1LC1RF_1LA---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RG_1LC0RE_1RC1LF_1RA---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10427_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_0RB1RE_1LF0LD_---0LA_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10427_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_0RD1RE_1LD1LF_---0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_10427_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1LA0LE_1LF0LC_1LC1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.
