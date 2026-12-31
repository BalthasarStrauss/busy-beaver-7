(* SBC7_12301.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12301) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12301_00 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD1LF_0LE---_0RG0LF_1LG1LB_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12301_01 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0LD_1LE0RE_0LF0LC_0RG1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12301_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0LD_1LE0RG_0LF0LC_0RG1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12301_03 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RA_0LE1LD_1RF1RC_1RA---_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12301_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RA_0LE1LD_1RF1RC_1RA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12301_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RA_1LE1RD_1RC0LD_0RC1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12301_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RA_1LE1RD_1RC0LD_0RC1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12301_07 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RA_1LE1RD_1RC0LD_0RC1LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12301_08 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RA_1LE1RD_1RC0LD_0RC1LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12301_09 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RA_1LE1RG_1RC0LD_0RC1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12301_10 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RB_1LE0LD_0LF1LD_1RA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_12301_11 : ~halts (TM_from_str "1RB1RG_0RC0RF_0RD0RG_1LE0LC_1LF---_0LA0RF_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_12301_12 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LC0LD_0LE---_1LF1LC_0RA1RF_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_12301_13 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LC0LD_0LE---_1LF1LC_0RA1RF_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_12301_14 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RA_0LE---_1LF0LC_0RC1LA_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
