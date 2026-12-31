(* SBC7_18019.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18019) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18019_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LA1RA_1RE1LE_0RB0LG_0RE0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18019_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RA_1LE1LB_0LB0LG_0RC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_18019_02 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD1RA_1RF1LE_0LB0LB_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18019_03 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD0RA_1LE0RA_1RE1LF_0RF0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18019_04 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0LD_0RE1LB_1RA0RF_1LD1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18019_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF0RA_1LE1RC_0LB0LF_1LC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18019_06 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_0LG1LC_1RA0RF_1LB1RC_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18019_07 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA0RG_1LC1RE_0RF---_0RB0RF_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18019_08 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA---_1LA1RD_1RG1RF_1RE0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18019_09 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RE0LB_0RB---_0RA0LF_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_18019_10 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD1RF_0RE0RC_0LF0RB_1LA1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18019_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RC_1LE0LF_0RD0RB_1LA1LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18019_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RE_1LE0LF_0RD0RB_1LA1LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18019_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LG_0RD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_18019_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA1LG_0RD1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
