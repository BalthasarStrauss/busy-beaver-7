(* SBC7_5690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_5690_00 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0RD_1RA0LE_0LG1LA_0LD---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_5690_01 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0RD_1RA0LE_0LG1LA_0LD---_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5690_02 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1LF_1RA0LE_1RB0LC_0RD1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_5690_03 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1LG_1RA0LE_1RB0LC_0RD---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5690_04 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RG_0LG0RE_0RC1LA_0LD---_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_5690_05 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RG_1RA0LE_1LF0LC_0RE0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5690_06 : ~halts (TM_from_str "1RB0RD_1RC0RF_1RD0LE_0LC0RD_1RF1LF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5690_07 : ~halts (TM_from_str "1RB0RD_1RC0RF_1RD0LE_0LC1RD_1RF1LF_0RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5690_08 : ~halts (TM_from_str "1RB0RD_1RC0RF_1RD0LG_1LE1RF_0LB1LE_0RC0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_5690_09 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RA_0LE0RF_1LF0RE_1LC0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_0RA0LA_0RE0LF_1RF0LE_1RC0RE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5690_10 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RA_1LE---_1RE1LF_0LA0LE_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5690_11 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RA_1LE---_1RE1LF_0LA0LE_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5690_12 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RA_1LE---_1RE1LF_0LA0LE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_5690_13 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RA_1LE---_1RE1LF_0LA0LE_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5690_14 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RG_0LE0RA_1LF1RE_1RD0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
