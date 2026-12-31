(* SBC7_11471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11471_00 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0LF_1RG0RE_1LB---_0RB1LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11471_01 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0LF_1RG1RE_0LF---_0RB1LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11471_02 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RE_1RF1LC_---0LB_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11471_03 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD1RE_1RG1LC_---0RF_0LC0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11471_04 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LB0RC_0LB1LE_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11471_05 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LB0RC_0RF1LE_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11471_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LF0RC_0LB1LF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11471_07 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_0LF0RC_0LB1LF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11471_08 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_0LE1RG_1RF0RC_0LB1LF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11471_09 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD0LE_1LE0RE_0LB0LG_0LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RF_0LD0RE_1RE0LE_0RB0RG_0RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11471_10 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD0RG_0LE0RC_1LB---_0LE1RC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11471_11 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_0RF0LE_1RG1LF_0LE0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11471_12 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_0RG0LE_0LF1LE_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11471_13 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_0RG0LE_1RG1LF_0LE1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11471_14 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA---_0RG0RE_0LF1LG_0LB1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
