(* SBC7_18796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18796_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_0LF0LE_1RB1LF_0RA0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18796_01 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_1RB0LE_1RB1LF_0RA0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18796_02 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_1RB0LE_1RB1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18796_03 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0LF0LE_1RB1LF_0RA0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18796_04 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0RB0LE_1LF0RD_1LA---_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18796_05 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_1LG0LE_1RB1LF_0RF0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18796_06 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RF_1RE0LG_1RF0LB_1LA---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18796_07 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RG_0RE1LD_1LE1RF_---0RA_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18796_08 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RG_1RE0LG_1RF0LB_1LA---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18796_09 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RG_1RE0LG_1RF0LB_1LD---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18796_10 : ~halts (TM_from_str "1RB0LG_1RC0RC_0LD0RA_0RB1RE_1LF---_0LE0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18796_11 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_1RE0LE_1LF1LE_1LA0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=111111 d1a=- *)
Lemma sbc7_18796_12 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RF_1LA1LE_---1LC_0RA0LC_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;1;1] [0] [1;1;0;0;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18796_13 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RF_0RG0LE_1LA1LF_0LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LF_0LG0RE_1RA1RF_0RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18796_14 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB1RA_1LE1RF_1LF1LB_1LA1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
