(* SBC7_6942.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6942) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6942_00 : ~halts (TM_from_str "1RB1LA_0LA1LC_0LF0RD_0LB0RE_1RF---_0RG0LD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1RC_0RF0LD_0RB0LE_1LF---_0LG0RD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6942_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB1RD_1LE0RE_0RF1LG_0LA---_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6942_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB1RD_1LE0RE_0RF1LG_0LC---_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6942_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB1RD_1LE0RE_1RF1LG_0LA---_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6942_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB1RD_1LF0RE_0RF1LC_0LA0LG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6942_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB1RD_1LF0RE_0RF1LC_0LC0LG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6942_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB1RD_1LF0RE_0RF1RC_0LA0LG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6942_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RB1RD_1LF0RE_0RF1RC_0LC0LG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6942_08 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD---_1RE0RA_1LF0LD_0LG0LF_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD---_1LE0LA_1RF0RD_0RG0RF_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6942_09 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LE_1RA0RA_0LG1LF_---0LE_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6942_10 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LE_1RA0RA_0LG1LF_---0LE_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6942_11 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LE_1RA0RA_0LG1LF_---0LE_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6942_12 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LE_1RA0RA_0LG1LF_---0LE_1RG1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6942_13 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0LE_1RA0RA_0LG1LF_---0LE_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6942_14 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE0LE_1LF---_0LE1LA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
