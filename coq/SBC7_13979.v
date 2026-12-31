(* SBC7_13979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13979_00 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA0RE_0RC0LG_0RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13979_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA0RE_0RC1LG_0RD1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13979_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA0RG_0RC0LB_0RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13979_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA0RG_0RC0LG_0RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13979_04 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RF_0LA1RG_0RC1LD_1LB0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13979_05 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD---_1LA0RE_1RF0LG_1RD1LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13979_06 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RC_0RE0RB_1RF0LG_0LE---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_13979_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RG_1RE0RD_1LA0LF_0LD0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13979_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1LG_1LA0RE_1RC0LF_1LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13979_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1LG_1LA0RE_1RC0LF_1LA1RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13979_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RC_0RE0RB_1RF0LG_0LE---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_13979_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RG_1RE0RD_1LA0LF_0LD0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_13979_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RG_1RE0RG_1LA0LF_0LD0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13979_13 : ~halts (TM_from_str "1RB0LE_0RC1RC_0LD0RE_1RE1RG_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13979_14 : ~halts (TM_from_str "1RB0LE_0RC1RC_0RD0LF_1RE0RG_0LF1RB_1LA1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
