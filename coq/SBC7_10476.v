(* SBC7_10476.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10476) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_00 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD0LE_1RE---_1LF1LB_0RA0LG_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_01 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD0LE_1RE1LE_1LF---_0RA0LG_0LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_02 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD0LE_1RE1LE_1LF---_0RA0LG_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10476_03 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD1LG_1LE---_1RF1LF_1RA0LC_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_04 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LB1RD_0LE---_1LF0LE_0RA0LG_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_05 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LB1RD_0LE---_1LF0LE_0RA0LG_0LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_06 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LB1RD_0LE---_1LF0LE_0RA0LG_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_07 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LB1RD_0LE---_1LF0LE_0RA0LG_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10476_08 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LB1RD_0LE---_1LF0LE_0RA0LG_1RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10476_09 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC1LD_0RD1LE_1LF0LD_1RA1RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01001 *)
Lemma sbc7_10476_10 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RA_0LE0LC_1RB1RC_0RD0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10476_11 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RA_1LE0LC_1RC0LC_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10476_12 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RA_1LE1LF_1RC0LC_0RE0LG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10476_13 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RA_1LE1LF_1RC0LC_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10476_14 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RE_1LE---_1LF0LC_1LG1RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [1;1;1] 15000%N. Qed.
