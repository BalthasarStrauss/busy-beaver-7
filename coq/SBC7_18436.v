(* SBC7_18436.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18436) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18436_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD1LE_1LE1RA_0LF0RB_0LA0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18436_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD1LE_1LE1RA_0LF0RB_1RE0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18436_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1LA1LF_0RA0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18436_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LF0LE_1LE1LF_0RA0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18436_04 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RC0LE_0LG1LF_0RA1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18436_05 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RC0LE_0LG1LF_0RF0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18436_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RC0LE_1LB1LF_0RA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18436_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RC0LE_1LB1LF_0RA1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18436_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RC0LE_1LD1LF_0RD0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18436_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RF0LE_0RA1LE_0RD1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18436_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RF0LE_0RA1LE_1RA1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18436_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_1RG0LE_---1LF_0RA0LE_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18436_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LD_0LE0RF_1LA1RE_0RB0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18436_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LD_0LE0RF_1LA1RE_0RB0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18436_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LD_0LE0RG_1LA1RF_1LA---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
