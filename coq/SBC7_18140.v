(* SBC7_18140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18140_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA0RA_1LF0RF_1RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18140_01 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA1RA_1LF0RF_1RE1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18140_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA1RA_1LF0RF_1RG---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18140_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA1RE_1LF0RF_1RE1RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18140_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0LG_1LE1RA_1LF---_0LA0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18140_05 : ~halts (TM_from_str "1RB0LC_0RC0RF_0RD0LG_1RE1RA_1LA0LE_0LD---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18140_06 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LG_1RE0RB_1LA0LF_1RD1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_18140_07 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RF_1LE---_1RE1LF_1LA0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_18140_08 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0LG_1LE0LG_1RA1LF_0LA---_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18140_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1RD_1LA0RG_---1RF_1RD0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18140_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LB_1LE1RA_1RG1LF_0LA0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18140_11 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD0LE_1LE0RC_1RA1LE_0RA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_18140_12 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RF_0LD0LE_1LA0RG_1RE---_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18140_13 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RF_0LE0LC_1RF0LC_1RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18140_14 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RG_0LD1LE_1LA0RA_0RE1RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
