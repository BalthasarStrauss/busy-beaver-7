(* SBC7_5687.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5687) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5687_00 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5687_01 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0RD_0RE0LE_1LC1RF_0RC1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5687_02 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA0RF_1LE0LD_1LC0RC_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_1RA0LF_1RE0RD_1RC0LC_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5687_03 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA1LF_0RE0LE_1LC1RG_0RA---_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5687_04 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LA1LF_0RE0LE_1LC1RG_0RA---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5687_05 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LC0LD_1RD1LE_0LB1RF_0RG0RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5687_06 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_0RB1LA_1RA0LF_1LG1RF_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5687_07 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_0RB1LA_1RA0LF_1LG1RF_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5687_08 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_0RB1LA_1RA0LF_1LG1RF_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5687_09 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD---_0RE0LE_1LG1RF_0RG0RB_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_5687_10 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0RG_1RC1LE_0LF0RD_1RB0LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_5687_11 : ~halts (TM_from_str "1RB0RD_1RC0RE_1LD0RG_1RC1LE_0LF0RD_1RD0LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5687_12 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD0LE_0LC---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5687_13 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD0LF_0LE---_0RA0LF_1LG1RF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5687_14 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD0LF_0LE0LG_0RA0LF_1LC1RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
