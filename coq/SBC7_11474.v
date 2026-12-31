(* SBC7_11474.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11474) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11474_00 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA1LG_0RE0LF_1LF1RC_0LB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA1RG_0LE0RF_1RF1LC_0RB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11474_01 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA1RF_0RE0LF_1LF1RC_0LB---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA1LF_0LE0RF_1RF1LC_0RB---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11474_02 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LD---_0RE1LE_0LG0RF_0RA0LB_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11474_03 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LD1RE_1RG1LC_---0RF_0LC0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11474_04 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LA---_1RE1LD_0RF1RF_0RG0RE_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11474_05 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LA---_1RE1LD_1LD1RF_1RG0RE_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11474_06 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LA---_1RE1LD_1LG1RF_1RG0RE_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_11474_07 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD---_0RA0RE_1RF0LE_0LB1LD_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11474_08 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD---_1LB1RE_0RA0RF_1RG0RE_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11474_09 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD---_1RE1LD_1LG1RF_1RG0RE_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11474_10 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD1RG_0RC0RE_---0RF_1LB0RA_1RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11474_11 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0RG_---1LE_0RF0LD_0LG0LC_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11474_12 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA0RG_---1LE_0RF0LD_1RC0LC_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11474_13 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LB0RF_0LE0LA_0LG1LC_1RA1LE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11474_14 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LB0RF_0LE0LE_0LG1LC_1RA1LE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
