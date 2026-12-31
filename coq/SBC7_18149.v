(* SBC7_18149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18149_00 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RB_1LA1RB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18149_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0RB_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18149_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1LG_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18149_03 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RG_0LE1RF_1RE1RF_1LA0RC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18149_04 : ~halts (TM_from_str "1RB0LD_0RC0RA_1RD1RG_1RE1LF_0LD---_0LA1LC_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18149_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1LA_1LE---_0LG0RB_1RE1RG_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18149_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RA_0LE0LB_1RB1LF_0RC1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_18149_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE1RG_1LF0LD_0LB1RF_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18149_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1LD_0RE0LB_1LF1RA_0LA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18149_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LE_0LE1LD_0RF1LE_0LA1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18149_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE0LB_0RF1LE_0LA1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18149_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE0LG_0RF1LE_0LA1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18149_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE1LD_0RF1LE_0LA1LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18149_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0RF0LE_1RD0LB_0LA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18149_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LE_1RF0LB_0RG---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
