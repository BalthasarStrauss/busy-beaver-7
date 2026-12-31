(* SBC7_11470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_00 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_0RG0LE_1RG1LF_0LE0LG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_01 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_0RG0LE_1RG1LF_0LE1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_02 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_0RG0LE_1RG1LF_0LE1RB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11470_03 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_1RE0LB_0LG1RF_0RA1LF_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11470_04 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA---_1RF0LB_0LG0RF_1RA0LG_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_05 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA1LD_0LF0RE_1LF1RC_0LB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA1RD_0RF0LE_1RF1LC_0RB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_06 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD0RA_1RC0LE_1LD1RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_11470_07 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD0RA_1RG0LE_---0LF_1LC1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD0LA_1LG0RE_---0RF_1RC1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11470_08 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA0LF_0RE---_1LF1RB_0LB0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_09 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD---_0RE1RE_0LF0RG_1RG1LE_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_10 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD---_0RF0LE_1RG1LF_0LE0RG_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11470_11 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD---_1RG1LE_0LD0LF_0RA1RE_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11470_12 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD---_1RG1LE_0LD0LF_0RA1RE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11470_13 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0LE_0RF1LC_0RA0LB_0LG0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11470_14 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0LE_1RE1LC_0RA0LF_---0RG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
