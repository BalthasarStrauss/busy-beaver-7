(* SBC7_11056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11056_00 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RB1LD_1LA0LD_1RF---_1RG0RC_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_01 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RB1LD_1LA0LD_1RF0RG_1RB0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_02 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RB1LD_1LA0LD_1RF1RG_0LE0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RB1LD_1LA0LD_1RF1RG_1RB0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_04 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RB1LD_1LA0LD_1RF1RG_1RB0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_05 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RF0LD_1LA1LD_---1RC_1RA0RG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_06 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RF0LD_1LA1LD_1LG1RC_1RA1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11056_07 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG1LD_0LB0LD_0RF0LB_1RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_11056_08 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG1LD_0LB0LD_0RF0LG_1RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_09 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG1LD_1LA0LD_1RF1RA_0LE0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11056_10 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG1LD_1LA0LD_1RF1RA_1RB0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11056_11 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LA0LD_0LG1LE_1LF0RF_1LA0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LE_1RA0RD_0RG1RE_1RF0LF_1RA0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_11056_12 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LA1LD_0RD0LC_1RF1LD_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat D G E [1] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11056_13 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LA1LD_0RD0LC_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11056_14 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LA1LD_0RD0LC_1RF1RA_0LE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.
