(* SBC7_18079.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18079) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18079_00 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LD_0RE0LG_1LE1RF_0RD1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18079_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD0LG_1LE1RF_0LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18079_02 : ~halts (TM_from_str "1RB0LC_0LC---_0LD1LC_1RD1RE_1RA0RF_1RG0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18079_03 : ~halts (TM_from_str "1RB0LC_0LC---_0LE1LD_1LE0LA_1RF0RC_1RB1RG_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18079_04 : ~halts (TM_from_str "1RB0LC_0LC---_0RD1LD_1RE0LA_1RG1RF_0RC0LC_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18079_05 : ~halts (TM_from_str "1RB0LC_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_0LC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18079_06 : ~halts (TM_from_str "1RB0LC_0LC---_1RE0LD_1LC0LD_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18079_07 : ~halts (TM_from_str "1RB0LC_0LC---_1RG1RD_0LE0LG_0LF1LE_1RF1RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18079_08 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA0RC_1RE0LF_1LD0RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18079_09 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1LE---_1RF0RF_0RA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18079_10 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA0RD_1LA0RF_1RD0LF_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18079_11 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1RD_0RE0LA_0RB1RD_1LG1RC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18079_12 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18079_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE0RF_0RB0RD_0LF0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18079_14 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD1RC_0LE0LC_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
