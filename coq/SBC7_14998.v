(* SBC7_14998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14998_00 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1RA_1RE0LG_1LE0LA_0LC---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14998_01 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1RA_1RE0LG_1LE0LA_0LC---_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14998_02 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1RA_1RE0LG_1LE0LA_0LC---_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14998_03 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1RA_1RE1LG_1LE0LA_0LC---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=11000 d1=01000 d1a=1 *)
Lemma sbc7_14998_04 : ~halts (TM_from_str "1RB0RF_0RC0RB_0RD0RG_1LE0LD_0LD0LF_1LA0RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [0] [0;1;0] [0] [1;1;0;0;0] [0;1;0;0;0] [0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14998_05 : ~halts (TM_from_str "1RB0RF_0RC0RB_0RD1LE_1LB1RA_0LF---_0LG1RD_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14998_06 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD1RA_0LE0LA_0LG0RF_0LE---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14998_07 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD1RE_0RC1LG_1RF0RF_1LA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14998_08 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD1RF_0LE1RA_1LA1LD_0LD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14998_09 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD1RF_0LE1RA_1LA1LD_0LD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14998_10 : ~halts (TM_from_str "1RB0RF_0RC0RB_1RD0LA_1LE0RF_---0LF_1LG0LD_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14998_11 : ~halts (TM_from_str "1RB0RF_0RC0RC_1RD---_0LE0LE_1RF1LD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14998_12 : ~halts (TM_from_str "1RB0RF_0RC0RC_1RD1RA_0LE---_1RF0LE_1LG0RB_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14998_13 : ~halts (TM_from_str "1RB0RF_0RC0RC_1RD1RA_0LE1RE_1RC1LF_1LD1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E D B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14998_14 : ~halts (TM_from_str "1RB0RF_0RC0RC_1RD1RA_1RE---_1RF0LE_1LG0RB_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
