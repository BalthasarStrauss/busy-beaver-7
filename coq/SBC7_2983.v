(* SBC7_2983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2983_00 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RF_1LA1RE_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2983_01 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RF_1LA1RE_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2983_02 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RF_1LA1RE_0LA0RB_0RE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2983_03 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RF_1LA1RE_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2983_04 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RF_1LA1RE_0LA0RB_0RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2983_05 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LA0RF_1LA1RE_0LA0RB_0RE1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=0110 d1a=011 *)
Lemma sbc7_2983_06 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LB0RA_1RG0RE_0LC1LF_0LE1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_1RB0LA_1LG0LE_0RC1RF_0RE1RB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;1;1;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=110 d1a=- *)
Lemma sbc7_2983_07 : ~halts (TM_from_str "1RB0LD_1RC1LD_1RD1RG_1LE0RA_0RF1LB_0LA0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2983_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA---_0RE1LA_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2983_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA---_0RG1LA_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2983_10 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA---_1LA1LE_0RA1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2983_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA---_1LA1LE_0RA1RF_1LD0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2983_12 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA---_1LA1LE_0RA1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_2983_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA0LF_---1LA_1LC1LE_0RC1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2983_14 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LA0LF_---1LA_1RF1LE_0RC1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
