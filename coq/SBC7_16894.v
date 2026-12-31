(* SBC7_16894.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16894) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16894_00 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RA_1RE0RB_0RF0LG_1LC---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16894_01 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RA_1RE0RB_0RF0LG_1LD---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16894_02 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RA_1RE0RB_0RF0LG_1LG---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16894_03 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RA_1RE0RB_1RF0LG_0LG---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16894_04 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LB---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16894_05 : ~halts (TM_from_str "1RB1RD_1RC0RD_0LB0RG_1LE---_0LF0LA_1RD0LC_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16894_06 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD1RG_0RF1LE_1LB0LC_---0RE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16894_07 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA1RG_1LE0RF_0LG0LD_0LB---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16894_08 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA1RG_1LE0RF_0LG0LD_0LE---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16894_09 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LD---_0RE0LD_1LF1RG_1LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16894_10 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LD---_1RE1LD_1RG0LF_0RB1LA_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16894_11 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA---_0RE0LD_1LC1RF_0RG0RC_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16894_12 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA---_0RE0LD_1LF1RG_1LA0RD_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16894_13 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA---_0RE0LD_1LF1RG_1LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16894_14 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0RD_0RE0LD_1LC1RF_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
