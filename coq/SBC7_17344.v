(* SBC7_17344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17344_00 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1RF_1LB0LE_0LB1LD_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17344_01 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1RF_1LB0LE_0LE1LD_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17344_02 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1RF_1LB0LE_0LE1LD_---0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17344_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1RF_1LB0LE_0LE1LD_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17344_04 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD0RF_1LE0LD_0LF1LA_0RA1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17344_05 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RF_0LE0RA_0RD1LC_1LF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17344_06 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RG_0LE---_0LE1LF_1LB0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17344_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC1LD_1RF0LE_0LB0RD_1LE0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC1RD_1LF0RE_0RB0LD_1RE0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17344_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC1LD_1RF0LE_0LB0RD_1LE0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC1RD_1LF0RE_0RB0LD_1RE0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17344_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0LD_1RF1LE_0LF0LC_1RG1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17344_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0RA_0RB1RE_1LB0LC_0LA1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17344_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD0RA_1RC1RE_1LB0LC_0RC1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17344_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD1LC_1LE0RC_1RB1RC_0RA0RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17344_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LD1RG_1LA1RE_1LF---_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17344_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD0RA_1RE1LF_0LD---_0LA1LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
