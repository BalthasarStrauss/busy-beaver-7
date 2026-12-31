(* SBC7_18211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18211_00 : ~halts (TM_from_str "1RB---_1LC1LE_0RD0RC_1LA0RG_1RD0LF_1LE0LD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18211_01 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1LD_0LE1RF_1RC1LD_0RG0RA_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18211_02 : ~halts (TM_from_str "1RB---_1LC1LE_1LE0LD_1LA0RF_1RD0LC_1RG0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18211_03 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_1LE0RD_0RF0LB_1RA1RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18211_04 : ~halts (TM_from_str "1RB---_1LC1LE_1RE1LD_0LC1RF_0RD1LD_0RG0RA_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18211_05 : ~halts (TM_from_str "1RB---_1LC1LE_1RF0LD_0RA1LF_1RD1RC_1LB0RG_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C E [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18211_06 : ~halts (TM_from_str "1RB---_1LC1LE_1RF0LD_0RA1LF_1RD1RC_1LB0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C E [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18211_07 : ~halts (TM_from_str "1RB---_1LC1LE_1RG0LD_1LA0RC_1RD0LF_1LE0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18211_08 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LC_0RE1RA_0LF1RA_1LC0RG_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18211_09 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1RE0LB_1RB0RA_0RF1RG_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18211_10 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1RE0LF_1RB0RA_1LC1RG_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18211_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF0LB_1RD0RA_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18211_12 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF0LB_1RD0RA_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18211_13 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF0LD_1RD0RA_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18211_14 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF0LD_1RD0RA_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
