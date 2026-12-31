(* SBC7_18370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18370_00 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_0RA0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18370_01 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_0RA0LG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18370_02 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_0RA0LG_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18370_03 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_0RA1LG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18370_04 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_0RA1LG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18370_05 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_1RF0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18370_06 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_1RF0LG_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18370_07 : ~halts (TM_from_str "1RB0LC_0RC1RC_0RD0LF_1RE---_1RF1LB_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18370_08 : ~halts (TM_from_str "1RB0LC_0RC1RC_1RD0RG_1RE0LE_0LF0RC_1LA1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18370_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE1RA_---1LF_0LA0RF_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18370_10 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0LG_0RA1LE_1RC---_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18370_11 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0LG_0RA1LE_1RC---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18370_12 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0LG_0RA1LE_1RC---_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18370_13 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RC_0RA1LE_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18370_14 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RC_0RA1LE_1RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
