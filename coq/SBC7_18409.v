(* SBC7_18409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18409_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1RG_0RE1LA_0LB1RE_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18409_01 : ~halts (TM_from_str "1RB0LC_1LB0RA_0RD0RE_1LE1RF_0LF---_1RG0LA_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18409_02 : ~halts (TM_from_str "1RB0LC_1LB0RA_0RD1LG_1LE1RF_0LF0RC_1RC0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18409_03 : ~halts (TM_from_str "1RB0LC_1LB0RA_1LD0RE_1RC0RF_1RD1RG_0RC1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18409_04 : ~halts (TM_from_str "1RB0LC_1LB0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18409_05 : ~halts (TM_from_str "1RB0LC_1LB0RC_0RF1LD_0LE0RB_1RC1RG_0LA1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18409_06 : ~halts (TM_from_str "1RB0LC_1LB0RC_0RF1LD_0LE0RB_1RC1RG_1LD1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18409_07 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RE0LD_0LG0RC_1RF---_1RD0LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18409_08 : ~halts (TM_from_str "1RB0LC_1LB1RC_1RG0RD_0LE---_0LF0RC_1LA1RF_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18409_09 : ~halts (TM_from_str "1RB0LC_1LC---_0RA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18409_10 : ~halts (TM_from_str "1RB0LC_1LC---_1RF0LD_0LE1RB_0RF1RG_1RG0RD_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18409_11 : ~halts (TM_from_str "1RB0LC_1LC0LA_0RE0LD_0LC0RG_1LF1RG_0LB---_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_18409_12 : ~halts (TM_from_str "1RB0LC_1LC0LA_0RF0LD_1LE0RG_0LB---_1LE1RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18409_13 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RF1LD_0RD0LE_1LA---_1RG0RF_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18409_14 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RF1LD_0RD0LE_1LA0RC_1RE0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
