(* SBC7_18162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18162_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_0RG1RE_0RF0RD_0LA0LC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18162_01 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LE_1LF0LE_0RA1LA_1RB---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18162_02 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LF_0RA1LE_1RE0LF_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18162_03 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RA_1LA0LF_1LA1RG_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18162_04 : ~halts (TM_from_str "1RB0LE_0LC---_1RA0LD_1LC1RD_1RG1RF_1RE0LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18162_05 : ~halts (TM_from_str "1RB0LE_0LC---_1RD1LD_0RA0RG_1LF0LE_1RG0LE_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18162_06 : ~halts (TM_from_str "1RB0LE_0LC---_1RG1RD_1RE0LF_0RF0RB_0RC0LA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18162_07 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RE0RD_0RC---_1LA1RA_0RD0LG_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18162_08 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1LC_0LF1RA_0RF1RE_1LG1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18162_09 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RE0LD_1RE1LD_1RF0RA_1LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18162_10 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RE0LD_1RE1LD_1RF0RA_1LC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18162_11 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LG1RD_0RE---_0RF0LB_1LC1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [1] [0;1;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18162_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RE1LA_1RA0RF_0LF1LC_1LG0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_18162_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1LD_0RA0RG_1LC1LB_0RC---_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18162_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA1RD_1LA0RG_1LA0LD_1RD---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
