(* SBC7_18435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18435_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RG_1RF0LE_1LD1RE_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18435_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RG_1RF1LE_0RA1LE_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18435_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_0RE1LD_1RG---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18435_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB0LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18435_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18435_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18435_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18435_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18435_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18435_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18435_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18435_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18435_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD0RA_0RF1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18435_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD0RA_0RG1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18435_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1RE_1RF0LC_1LA---_0RE0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
