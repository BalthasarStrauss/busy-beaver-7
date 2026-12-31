(* SBC7_19801.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19801) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19801_00 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RF_0LA---_1LG1LF_0RB0RC_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19801_01 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RA_0RG0LA_0RF1RG_---0LC_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19801_02 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RA_1RB0LA_0RF1RG_---0LC_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19801_03 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RA_1RB0LA_0RF1RG_---0LC_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19801_04 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RA_---0LA_0LF0RG_0RB1LD_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19801_05 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RA_---0LA_0LF0RG_1LA1LD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19801_06 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1LG_1LE0RB_1RF0LE_0LA0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19801_07 : ~halts (TM_from_str "1RB1LE_1RC0LF_0RD---_1LE1RG_0LB0RC_0RD1LE_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19801_08 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0LF_0RA0RE_0LB1LF_0LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0RF_0LA0LE_0RB1RF_0RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19801_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_0LG0LA_0RB0LC_1LD1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19801_10 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_0LG0LA_0RB1LG_1LD1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19801_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_0RB0LA_0RE0LC_0RG1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19801_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_0RB0LA_0RE0LC_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19801_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_0RB0LA_0RE0LC_1LG1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19801_14 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RA_1LF0LA_0RE0LC_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
