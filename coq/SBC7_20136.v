(* SBC7_20136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=8 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_20136_00 : ~halts (TM_from_str "1RB1RD_0LC1LE_1RG1LD_1RA0LB_---0LF_0LA0RC_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat D G D [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20136_01 : ~halts (TM_from_str "1RB1RD_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20136_02 : ~halts (TM_from_str "1RB1RD_0LC1RD_0LF0LD_0RE0RG_1LB0RA_1RF1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20136_03 : ~halts (TM_from_str "1RB1RD_0LC1RD_1RA0LD_0RE0RG_0LF0RB_1LA1LE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20136_04 : ~halts (TM_from_str "1RB1RD_0LC1RE_0LA1LD_0LE1LC_1RA1RF_---0RG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20136_05 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LA1LD_0RE0LC_1RG0RF_0LD---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20136_06 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LA1LD_0RE0LC_1RG0RF_1RG---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20136_07 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LD1RD_0RE0LF_1RC0RG_1LA1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20136_08 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA1LD_0RE0LC_1RG0RF_1RG---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20136_09 : ~halts (TM_from_str "1RB1RD_0LC1RG_1LB0LD_1RE0LA_0RF0RC_0RB0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20136_10 : ~halts (TM_from_str "1RB1RD_0LC1RG_1LB0LD_1RE0LA_0RF0RC_0RB0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20136_11 : ~halts (TM_from_str "1RB1RD_0LC1RG_1LD1RD_0RE0LF_1RC0RG_1LA1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20136_12 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RF0LD_0RE1LB_1LB1RC_0LA0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20136_13 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RB_1RE1RA_0LF0RG_0LA1LE_0LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20136_14 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0RB_1RE1RA_1LF1RD_0LG0RG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.
