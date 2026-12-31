(* SBC7_18091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_18091_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD---_1LE1RG_1LF0LD_0LB1RF_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18091_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1LD_0RE0LB_1LF1RA_0LA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18091_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1LD_0RE0LB_1LF1RA_0LA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18091_03 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RA_0RE0LB_1LF1LB_0LA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18091_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RA_0RE0LB_1LF1RA_0LA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18091_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RA_0RE0LB_1LF1RA_0LA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18091_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD1RA_0RE0LB_1LF1RA_0LA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18091_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE0LG_0RF1LE_0LA1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18091_08 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0RF0LE_1RD0LB_0LA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18091_09 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0RF0LE_1RD0LB_0LG0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18091_10 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LE_1RF0LB_0RG---_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18091_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RE_1RB0LE_1RF0LB_0RG---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18091_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RE_1RB0LE_1RF0LB_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18091_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD1LF_1LB1RE_0RA0RF_1RG---_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18091_14 : ~halts (TM_from_str "1RB0LD_0RC1LE_0LD1RF_0LE0RC_1RA1LC_0RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.
