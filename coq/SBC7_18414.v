(* SBC7_18414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18414_00 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LA0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18414_01 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LA0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18414_02 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LG0LA_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18414_03 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LG0LA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_18414_04 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LG0LA_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [1;0;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_18414_05 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LG0LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18414_06 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LG0LA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18414_07 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LG0LA_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18414_08 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_0LG0LA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18414_09 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_1LG0LA_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18414_10 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_1RE0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18414_11 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_1RE0LA_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18414_12 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_1RE0LA_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18414_13 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_1RG0LA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18414_14 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LE_1LE1RA_0LF0RG_1RG0LA_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.
