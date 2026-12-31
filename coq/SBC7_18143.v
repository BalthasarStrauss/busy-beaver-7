(* SBC7_18143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18143_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18143_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18143_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1LC---_1LA1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18143_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RF_0LB1RD_1LF1RG_0RE0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18143_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RF_0LB1RE_1LF1RG_0RE0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18143_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD1RG_0LB1RF_0LD---_1LG0RE_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18143_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_0LE0LC_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18143_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_0LE0LC_0RF0RG_1RB0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18143_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RC_0LE0LC_0RF0RG_1RB0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_18143_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LE_0RE0RE_1LB0RC_---0RG_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [1] [1;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18143_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1RG_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18143_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1RF_1RE1LA_1RC0RE_0RA0RD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18143_12 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RE1RB_0RA1LB_1RF1RE_0RG---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18143_13 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LF1RB_0RE0LC_1RC1RG_1LA1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18143_14 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE0LG_1RB0RF_0RG---_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
