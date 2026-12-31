(* SBC7_18753.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18753) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18753_00 : ~halts (TM_from_str "1RB0LG_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18753_01 : ~halts (TM_from_str "1RB0LG_0LC1RA_1RD0RB_1RE0LE_0LF0RC_1LA1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18753_02 : ~halts (TM_from_str "1RB0LG_0LC1RA_1RD0RB_1RE1LE_0LF0RC_1LA1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18753_03 : ~halts (TM_from_str "1RB0LG_0LC1RB_0LF0RD_1RE0LC_0RC0RE_1RG---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18753_04 : ~halts (TM_from_str "1RB0LG_0LC1RC_0LA1RD_0RE0RF_1LF1RA_0RG---_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18753_05 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RF0LD_0LE0RC_1LA1RE_1RG---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18753_06 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RA1RD_1RE0RE_1LF0RC_---0RA_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18753_07 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RD0RB_1RE0LE_0LF0RC_1LA1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18753_08 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RD0RB_1RE1LE_0LF0RC_1LA1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18753_09 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RF0RD_0RE1RF_1LB---_0RA0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18753_10 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RF1RD_0RE0LF_1LF---_0RA0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18753_11 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LF0RD_1RE0RB_1RC0LC_1LA1RF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18753_12 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA0LD_0RE0RA_1RF0RE_1LA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18753_13 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA0LD_1RE0RA_1RF0LF_1LA0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_18753_14 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA1LD_0RE0LF_1RF1RA_0LC0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
