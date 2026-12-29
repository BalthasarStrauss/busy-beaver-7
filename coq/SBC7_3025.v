(* SBC7_3025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_3025_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB1RG_1RF1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3025_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1RF1LA_0RB1RG_0RF1LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3025_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RC1LA_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3025_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RC1LA_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3025_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RC1LA_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3025_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_0RC1LA_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3025_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_1RA1LA_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3025_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_1RA1LA_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3025_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_1RA1LA_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3025_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_0LE1RD_1RA1LA_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_3025_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RG_1LE1RD_1RC0RF_---0LC_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0000 d1=0111 d1a=0111 *)
Lemma sbc7_3025_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_0LA1LD_---0RF_0RG1RF_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_0RA1RD_---0LF_0LG1LF_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat F A A (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3025_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_0RE0LE_0LC1LA_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3025_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_0RE0LE_0LC1LA_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3025_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_0RE0LE_0LC1LA_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.
