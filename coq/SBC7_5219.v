(* SBC7_5219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_5219_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RB1LD_0LE---_1LB0LG_0RC1RC_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1LB1RD_0RE---_1RB0RG_0LC1LC_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5219_01 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RB1LD_0LE0RG_0LB0LA_1RC0LD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LF_1LB1RD_0RE0LG_0RB0RA_1LC0RD_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5219_02 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RD1LD_0LE0RG_1LA0LB_1RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5219_03 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RD1LD_0LE0RG_1LA0LB_1RA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5219_04 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RD1LD_0LE0RG_1LA0LE_1RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5219_05 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RD1LD_0LE0RG_1LA0LE_1RA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5219_06 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC1LD_1RF---_0LD1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5219_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC1LD_1RF---_0LF1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5219_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC1LD_1RF---_1RB1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5219_09 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RF0LD_1LE0RC_1RB0LE_1RD1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_5219_10 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RF0LD_1LE1RC_0LB0RC_0RG---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_5219_11 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RG0LD_1LE0LG_1LF1RA_1RA---_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5219_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RG1LD_0LE---_1LA0LB_1RA1RD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5219_13 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RG1LD_0LE---_1LA0LE_1RA1RD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000111 d1=101111 d1a=101 *)
Lemma sbc7_5219_14 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RG1RD_0LE0LE_1LB1LD_0RA1RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1;1;1] [1;0;1;1;1;1] [0;1;0;1;0;1] [1;0;1] [0;1;1;1] 15000%N. Qed.
