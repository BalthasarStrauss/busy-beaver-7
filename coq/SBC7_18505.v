(* SBC7_18505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18505_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_0RG0LE_1LA1RC_1RB---_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18505_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_0RG0LE_1LA1RE_0RG---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18505_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RB1LE_0RE0LC_0LF0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18505_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RB1LE_0RE0LC_0LG---_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18505_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RB1LE_0RE0LC_0LG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18505_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RB1LE_0RE0LC_0LG---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18505_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RB1LE_0RE0LC_1LF0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18505_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RG1LE_0RE0LC_0LG---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18505_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RD_1RG1LE_0RE0LC_0RD---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18505_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_---0LE_1LA1RC_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18505_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_---0LE_1LA1RE_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18505_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RC_1RE0LE_0LC0RF_0RG0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18505_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RE_1LC1RD_0RB0LF_1RG1LA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18505_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RA_0RE0LD_0LC1LB_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18505_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RA_0RE0LD_0LC1LB_0LF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
