(* SBC7_14958.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14958) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14958_00 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD0RA_1LE1RC_0LF0RG_0RA0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14958_01 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD0RA_1LE1RG_0LF0RC_0RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14958_02 : ~halts (TM_from_str "1RB0RE_1RC1RF_0RD1LA_1LE1RB_0LB0RG_0LG---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14958_03 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LC0LD_0LE1LD_1RE1RB_1RA1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14958_04 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD---_0LE1LD_1RA1RF_0RG0RA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14958_05 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD---_1LF0RE_0RF0LD_1LA1RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G E [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14958_06 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RG_0LB1RE_0RC0LD_0LG---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14958_07 : ~halts (TM_from_str "1RB0RE_1RC1RF_1RD0LG_1RE0RE_0LF---_0RA1RG_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14958_08 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_0RA1LD_0RG0LF_1LG---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G D E [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14958_09 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_1LF1LA_1LD1RF_1LG0LB_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14958_10 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD---_1LF1LA_1RF1RF_1LG1RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14958_11 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14958_12 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LB_1RE0LF_1LD0RA_1LD0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14958_13 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_0LC---_0RB1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14958_14 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LE_0LC---_0RE1LF_1LA0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
