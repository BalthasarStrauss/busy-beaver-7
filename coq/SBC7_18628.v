(* SBC7_18628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18628_00 : ~halts (TM_from_str "1RB0LE_1LC0LA_1RA0LD_1LB0LG_0RC0RF_1RE0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [0] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18628_01 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_18628_02 : ~halts (TM_from_str "1RB0LE_1LC0LE_0LF1LD_0RA0RG_1LB---_1RF0RD_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18628_03 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RD1LD_0RA0RF_1LB---_1RD1RG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D G [1] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18628_04 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RF1LD_0RA0RG_1LB---_0RF0RD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18628_05 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RF1LD_0RA0RG_1LB---_1RF0RD_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F D [1] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18628_06 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18628_07 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RF1LD_0RA0RG_1LA1RE_---1RD_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18628_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RA0LD_1LC0RA_1LF---_0RG0LD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C C A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18628_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE1RD_---1RE_1LF0RA_1RE0LG_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18628_10 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18628_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_---0RB_0RE1LC_1LF1RG_0LG0RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18628_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE0RD_1RF0LB_1LA1LG_0RB0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18628_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1LD_0RA---_0LB0RG_1RG0RB_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18628_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_1RF1RE_1LA1RC_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
