(* SBC7_13776.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13776) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13776_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LB_0RF0LE_1RC0LB_0LA0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13776_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LB_0RF0LE_1RC0LE_0LA0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13776_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LB_0RF1LE_0LD1RA_0LA0RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13776_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_0RC1RA_0LE1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13776_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LF_1RE0LE_1RC0LB_1RD0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13776_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0RF1LE_0RA1RF_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13776_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_1LA1LE_1LF0RB_0RA0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13776_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_1LE1RC_1RF1RA_---0RA_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13776_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_0RG1RE_0LF---_0RC0LD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13776_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RE1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13776_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RE1LF_0RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13776_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1LE_0LC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13776_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_1RF0LC_---1LG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13776_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1RE_0LF---_0RG1LF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13776_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LE1RC_1RF1LA_1LB---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
