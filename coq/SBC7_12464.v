(* SBC7_12464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12464_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD---_1RF0LE_1LG1LD_1RA1RF_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12464_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD---_1RF0LE_1LG1LD_1RA1RF_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12464_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD0RA_---0LE_1RF1LE_1RA1LB_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12464_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD0RA_---0LE_1RF1LE_1RA1LD_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12464_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD0RA_1LB0RC_0RF1RE_1LD0LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12464_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD0RA_1LB0RC_0RF1RE_1LD0LD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12464_06 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD1LA_1RF0LE_1LF1LD_1RA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12464_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD1RB_1RF1LC_0LB1LE_0RA0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12464_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LG_1RE---_1RF0LF_1LB0RC_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12464_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0RF_1LA---_1LF1LB_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12464_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_0RE1LG_0LF1LB_1LA---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12464_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_0RE1LG_1LF1LB_1LA---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12464_12 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_1LA1LE_0RF1LB_---1LG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12464_13 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_1LA1LE_1RF1LB_---1RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12464_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1LC_1LA1LF_---1LB_0RF1LG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
