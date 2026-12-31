(* SBC7_11009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11009_00 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD---_1LE0RE_1RA0LF_1LE0LG_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11009_01 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD---_1LE0RE_1RA0LF_1LE1LG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11009_02 : ~halts (TM_from_str "1RB1RC_0RC0RC_1RD1LG_1LE0RE_1RA0LF_1LE1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11009_03 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0RE_1LE0LG_1RF1LC_0RA0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11009_04 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0RE_1LE0LG_1RF1LC_0RA0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11009_05 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0RE_1LE0LG_1RF1LC_1RA0RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11009_06 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0RE_1LE0LG_1RF1LC_1RA0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11009_07 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0RG_1LE0LB_1RF1LD_---0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11009_08 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0RG_1LE0LD_1RF1LD_---0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11009_09 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LA0RE_0LE---_0LF0RG_1RG1LE_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11009_10 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LA0RE_0LE---_0LF0RG_1RG1LE_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11009_11 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LD0RF_0LA0RE_0RC0LC_1LA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11009_12 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LD1RF_0LA0RE_0RC0LC_0RD1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_11009_13 : ~halts (TM_from_str "1RB1RC_0RC0RD_1RD0LF_1RE1LG_1LC1RA_0RC1LC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11009_14 : ~halts (TM_from_str "1RB1RC_0RC0RD_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
