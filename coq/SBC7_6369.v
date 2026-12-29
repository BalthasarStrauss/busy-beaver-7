(* SBC7_6369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6369_00 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RG0RB_0LF1LE_1RA0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6369_01 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RG0RB_0LF1LE_1RA0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_6369_02 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LG1LD_1LE0RF_1LF0LB_1RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_0RG1RD_1RE0LF_1RF0RB_1LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6369_03 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LG1RD_1RE1LE_---0RF_1RA0RB_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6369_04 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_0LE0LD_1RF1LD_0RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6369_05 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_0LE0LG_1RF1RA_1RF1LA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6369_06 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_0LE1LG_1RF1RA_1RF1LA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6369_07 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE0LG_1RF1LG_1RB1RF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6369_08 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RE1RF_1RB1LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6369_09 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1LE1LC_1RE1RF_1RB1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6369_10 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_1RE1LG_0RE1LF_0LG---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6369_11 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RF0RD_1RF1RE_1LD0LA_1LG0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6369_12 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RF1RD_1RG1LE_1RA0LB_0RA0LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6369_13 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RG0LD_1RE0LB_1RA0LB_1RD---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6369_14 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RG1LD_0LE1RA_0LF1LE_1RA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
