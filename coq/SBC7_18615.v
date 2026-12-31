(* SBC7_18615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18615_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_0LD0RE_1LA1RD_0RF0LC_1RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18615_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_0LD0RE_1LA1RD_1RF0RG_1RC0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18615_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA0RG_0RC1LF_0LF1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1LD_0RC1LF_0RD1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC0RF_0LC0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC0RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18615_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RF_0RC0RF_0LC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RG_0RC0RF_0LC---_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_08 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RG_0RC0RF_0LC---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_09 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RG_0RC0RF_0LC---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_10 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RG_0RC0RF_0LC---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18615_11 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RG_0RC0RF_0LC---_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18615_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_0LA1RG_0RC0RF_0LG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18615_13 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18615_14 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RF_0LA---_0RC0LB_1RG1RD_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
