(* SBC7_10428.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10428) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10428_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1RB0RE_1LD1LF_0LA---_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10428_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1RB1RE_1LD1LF_---0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10428_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_0RB0LE_1LF0RD_1LA---_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10428_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_1LA1RE_---0RF_1LD0LC_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10428_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_1RB0LE_1RB1RF_0LA---_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10428_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_1RG0LE_1LA0RF_0LE---_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10428_06 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_1RG0LE_1LA0RF_1LG---_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10428_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_1RG0LE_1LA1RF_0LA---_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10428_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_1RG0LE_1LA1RF_0LD---_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10428_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RC_1LA1LE_0LF0LD_0RA1LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LC_1RA1RE_0RF0RD_0LA1RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10428_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_1RB1LE_1RA0LC_0RE0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10428_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RF_1RB1LE_1RA0LC_0RE0RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10428_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RG_0RE0LE_1LA1RF_0RD---_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10428_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_0RE0LB_1RF0RB_0LA0LA_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10428_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD---_0RE0LB_1RF0RB_0LA0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
