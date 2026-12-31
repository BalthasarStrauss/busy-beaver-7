(* SBC7_12525.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12525) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12525_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD0LC_0RC1LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12525_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD0LC_0RC1LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12525_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD0LE_0RC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12525_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD0LE_0RC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12525_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD0LE_0RC1LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12525_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD0LE_0RC1LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12525_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD1RE_0RC1LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12525_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF1LE_0RE0LC_0RC1LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12525_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF1LE_0RE0LC_0RC1LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000 d1=001 d1a=1 *)
Lemma sbc7_12525_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RG_1RA1LE_1LC1LA_---1RE_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12525_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LC_1LA0LE_0LA1LB_---0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RC_1RA0RE_0RA1RB_---0LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12525_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LC_1LA0LE_1RE1LB_---0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1RC_1RA0RE_1LE1RB_---0LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12525_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RA_1LE1LE_0LA0LD_0RC1LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12525_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RA_1LE1LE_0LA0LD_0RC1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12525_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RA_1RF1LE_0LA0LD_1RC1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
