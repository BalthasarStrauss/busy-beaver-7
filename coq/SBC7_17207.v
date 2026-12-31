(* SBC7_17207.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17207) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17207_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA0RD_1LF1LA_0RD1RG_0LC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17207_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE0RE_1LB0RA_0RG0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17207_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LE_0RG---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17207_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LE0RD_---1RC_1RG0LF_0RB0LA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_17207_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LE1RD_---0RE_1RF0LG_0RB0RC_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17207_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LF0LD_0RA1LC_0LC---_1RG1LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17207_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LF0LD_0RA1RC_0LC---_1RG1LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17207_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LG1LD_0RB---_0RF0LA_0LG0RD_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17207_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LG1RD_---0LE_0RF0LE_1LG0RC_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17207_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE0LD_1LB1RG_0RF0LE_0LG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17207_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_0LB---_0LG0RB_0RD0LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17207_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_0LB0LG_1RA0RB_0RD0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17207_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_0LB0RG_1LD0RB_0RD0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17207_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA0RD_1RA0LE_1LF1RD_0LB0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17207_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LB_0RE0RA_1LC1RA_0RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
