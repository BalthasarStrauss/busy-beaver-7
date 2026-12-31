(* SBC7_12097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_12097_00 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE0LD_0RC0LG_1LF---_1RA0RF_0LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_12097_01 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE0LD_0RC0LG_1LF---_1RA0RF_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_12097_02 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE0LD_1LE0LF_1LA0RG_0LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_0RE0RD_1RE0RF_1RA0LG_0RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12097_03 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE1RB_1RC1RG_0LD0LA_0LG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12097_04 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LF0LD_0RE0LD_1RC---_1RG1LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12097_05 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LF0LD_0RE1LC_1RC---_1RG1LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12097_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LF0LD_0RE1RC_1RC---_1RG1LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0011 d1a=11 *)
Lemma sbc7_12097_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LG0LD_1RA0LE_1RB1LC_0RB---_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12097_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RD0LD_1RE0LA_0RB1LG_0LD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_12097_09 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RG0LD_1LE1LF_1RC0RA_1RA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12097_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LB_0RE0RA_0RA0LB_0LC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12097_11 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LB_0RE0RA_0RA0LB_0LE0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12097_12 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LD_1LE1LF_1RC0RA_1RA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12097_13 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA1LD_0RD1RE_1RG0LF_---1LC_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12097_14 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA1LD_0RD1RE_1RG0LF_---1LC_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
