(* SBC7_10600.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10600) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_10600_00 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_---1LE_1RA0LF_0LB0LC_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10600_01 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_0LA0LE_1RF1LD_0RD1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10600_02 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_0LA0LE_1RF1LD_0RD1LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10600_03 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RF_0LA0LE_1RF1LD_0RD1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10600_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RD_0RB0LE_0LE1LF_0LA0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10600_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_0LA0LE_0LE1LD_0RB0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10600_06 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_0LA0LE_0LE1LD_0RB0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10600_07 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_0LA0LE_0LE1LD_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10600_08 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_0LC---_1LG1LF_1RA0LE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10600_09 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_1LC1LF_0LA1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=11111 *)
Lemma sbc7_10600_10 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_1LC1RF_0LA1LC_1LA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10600_11 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_1LC1RF_0LA1LC_1RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10600_12 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_1LC1RF_0LA1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10600_13 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_1LE1LF_0LA1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=11111 *)
Lemma sbc7_10600_14 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0LE_1LE1RF_0LA1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1] 15000%N. Qed.
