(* SBC7_2801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2801_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RA_0RB0RG_0LF0LA_1RG1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2801_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RA_0RB0RG_0LF0LF_1RG0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2801_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RA_0RB0RG_0LF1LB_1RG0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2801_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RA_0RB0RG_0LF1RE_1RG0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2801_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RA_0RB0RG_1RC0LF_1RG0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_2801_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RA_0RB1RG_0LF0RG_1RG0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_2801_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RA_1LE0RA_1LA1LG_1RA0LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0RE0LA_1RE0LA_1RA1RG_1LA0RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_2801_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_---1LE_1RF1LG_1RB0RB_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0RE0LD_---1RE_1LF1RG_1LB0LB_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2801_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2801_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2801_10 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2801_11 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2801_12 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2801_13 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2801_14 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
