(* SBC7_18011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18011_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0RF_1LE---_1RF0RF_0LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18011_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RB_1LE---_1RF0RF_0LF1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18011_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_0LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18011_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RC_1LE---_1RF0RF_0RA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18011_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0LG_1RF1RA_1RB0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18011_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_0RB---_1RF0LB_1RB1RD_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18011_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD1LF_1RB0RG_1RC0LB_0RE1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A C [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18011_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LG_1LD0LE_1RA1RD_0RE1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18011_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0LE_1LE---_0LF0LB_1RA0RD_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18011_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1RF_1RE0RG_1RC0RE_0RA0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18011_10 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1RF_1RE1LA_1RC0RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18011_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD1RE_1LE1RD_0RF0RC_0RG0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18011_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1LG_0RA0RD_0LA1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18011_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LE1RF_---1RD_0RA0RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18011_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE1RE_0RA0RF_1RC0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
