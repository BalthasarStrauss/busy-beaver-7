(* SBC7_18678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18678_00 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LA1RD_0RE0RG_1LC1RA_0RE1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18678_01 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RD0RB_1RE1RB_1LA0RC_0LG---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18678_02 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RE0LD_1LA1RD_1RF---_1RG0LG_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18678_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD0RB_1RE0LE_1LA0RC_---0LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18678_04 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD0RB_1RE1LE_1LA0RC_---0LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18678_05 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD0RB_1RE1LE_1LA0RC_---0LG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18678_06 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RD0RB_1RE1LE_1LA0RC_---0LG_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18678_07 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0LD_1LA0RC_1RD1RB_---1LG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18678_08 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_0RE0LG_0LF---_1LA1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18678_09 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RG1RD_1RE0LG_0LA---_1LA1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18678_10 : ~halts (TM_from_str "1RB0LF_0LC1RD_0LA1RD_0RE0RG_1LC1RA_0RE1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18678_11 : ~halts (TM_from_str "1RB0LF_0LC1RD_0LA1RD_0RE0RG_1LC1RA_0RE1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18678_12 : ~halts (TM_from_str "1RB0LF_0LC1RD_0LA1RD_0RE0RG_1LC1RA_0RE1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18678_13 : ~halts (TM_from_str "1RB0LF_0LC1RD_0LA1RD_0RE0RG_1LC1RA_0RE1LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18678_14 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1RE0RG_0RA0RD_0RB1RC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
