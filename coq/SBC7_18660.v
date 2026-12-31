(* SBC7_18660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18660_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LG1LA_1RC---_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18660_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LG1LA_1RC---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18660_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LG1LA_1RC---_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18660_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LG1LA_1RC---_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18660_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LG1LA_1RC---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_18660_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LG1LA_1RC---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18660_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LG1LA_1RC---_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18660_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_---0LE_1LF1LA_1RC1RD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18660_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_---0RA_1LA1RE_1RG0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18660_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18660_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RA_0RF1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18660_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RA_0RG1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18660_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RG_0LE---_1LA1RF_1LA0RB_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18660_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1LF_0LE---_1LA0LF_0RA1LA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18660_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1LF_0LE---_1LA0LF_0RA1LA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
