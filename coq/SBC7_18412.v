(* SBC7_18412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18412_00 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RG1LD_0RD0LE_1LA0RC_1RE---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18412_01 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF1RD_1LA1RE_1LF0RA_0RD0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18412_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF1RD_1LA1RE_1LF0RA_0RD0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18412_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LF1RD_1LA1RE_1LF0RA_1RB0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18412_04 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RG0LD_0RE1RB_0LF---_1LA0RC_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18412_05 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LA0LC_1RF1RE_0LA0RD_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18412_06 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RD1RC_1LE0RG_0LB---_0RG0LA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18412_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18412_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RD0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18412_09 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_1LE1RF_0RD0RD_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18412_10 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_1LE1RF_1LG0RD_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18412_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RF1RE_---0RF_0RG0RD_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18412_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RF_0RA0RD_0RG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18412_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0RD_0RF0LB_1RF1LC_0RB1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18412_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0RD_0RF0LB_1RF1LC_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.
