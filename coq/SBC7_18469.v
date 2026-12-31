(* SBC7_18469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18469_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_1RF1LE_0RE0LC_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18469_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_1RF1LE_0RE0LC_1RC1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18469_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_1RF1LE_0RE0LC_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18469_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_1RG1LE_0RE0LC_1RC---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18469_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1RD_1RF1LE_0LD1RA_0RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_18469_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF0LD_1LE0LE_0LB---_0RG0RC_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [1;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18469_06 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0LE1RB_1RF1LC_1RA0RA_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18469_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LD0RD_1LA0LE_0LF---_0RB0RF_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18469_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LD1RA_1LA0LE_0LF---_0RB0RF_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18469_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA0RD_1RG1LE_0RE0LF_1LA---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18469_10 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RD0LD_1LA1RE_1RG1RF_---0RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18469_11 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RD0LB_0RE1RD_1LF1RC_0LG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18469_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD0LB_0LB1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18469_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD0LB_0LB1RE_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18469_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD0LB_1LC1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
