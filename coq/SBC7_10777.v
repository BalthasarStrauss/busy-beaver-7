(* SBC7_10777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_00 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LA0RF_1LA0LE_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_01 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LA0RF_1LA0LE_0RB1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_02 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LA0RF_1LA0LE_0RB1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_03 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LE0RE_0RB0LF_1LA0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_04 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LE0RF_1LA0LE_0RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10777_05 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LE0RF_1LA0LE_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_06 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LE0RF_1LA0LE_0RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_07 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LE0RF_1LA0LE_0RB1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10777_08 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1RF_1LE0LD_1RB1LD_---0RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10777_09 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LB---_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10777_10 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD---_1RF1LE_0LF1LC_0RG0LB_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD---_1LF1RE_0RF1RC_0LG0RB_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10777_11 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD1RG_1RE0LF_1RF1RA_1LD1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_12 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LA1LD_1RF0LE_1LA0LB_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10777_13 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD---_0RF0LE_1RF0LE_0LG0RA_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10777_14 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD0LA_1RF0LE_1LA0LB_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
