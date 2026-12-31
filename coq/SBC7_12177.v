(* SBC7_12177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12177_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA0RE_---1RG_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_12177_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RA1RE_---0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_12177_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_0LC1LD_0RF0RG_---1RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=10 d1a=11 *)
Lemma sbc7_12177_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_1LB0LA_1RA0RC_1RG---_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12177_04 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RF_1LG0RE_---0LC_1RA0RD_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_12177_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RF_1LG0RE_---0LC_1RA0RD_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12177_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD---_0LF0RE_0RG0LC_1RG1LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12177_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD---_0RA1RE_0LF0LD_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12177_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD---_0RA1RE_0LF0LD_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12177_09 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD0LF_1RA0LE_1LG0RF_0RD---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12177_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD0RF_1RA0LE_1LC1RC_---0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=110101 d1a=- *)
Lemma sbc7_12177_11 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD1RG_1LD0LE_1LF0LB_1LB0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_1RD1LG_1RD0RE_1RF0RB_1RB0LF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12177_12 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LE_0LE1RA_1LA1LC_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12177_13 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LE_0LE1RA_1LA1LC_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12177_14 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LF_1RE0RD_1LC0RA_0RG0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
