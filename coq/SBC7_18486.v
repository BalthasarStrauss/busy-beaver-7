(* SBC7_18486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18486_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_1RB1LE_0RE0LF_1LA---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18486_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_1RB1LE_0RE0LF_1LA---_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18486_02 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LA0RE_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18486_03 : ~halts (TM_from_str "1RB0LD_1RC0RC_0RD1LG_1LE1RF_0LF0RA_1RC1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18486_04 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_0RG0RF_---0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18486_05 : ~halts (TM_from_str "1RB0LD_1RC0RC_1RD1RG_1LA1RE_0RF0RC_0RB1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18486_06 : ~halts (TM_from_str "1RB0LD_1RC0RD_0LA---_0RG1LE_0LF0RB_1RD1RC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18486_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1RF_1LG0RE_0RC0LD_1RD---_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_18486_08 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD1RE_0LE0LF_1RG1LA_0LB0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18486_09 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD1RG_0RE1LF_1LF1RC_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18486_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA---_1LA1RD_1RF0LD_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18486_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD0RF_1LA1RD_0LA---_1RC1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18486_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RA_1RE1LC_0RF1LG_1LC1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18486_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LG_1LA0LC_1RF---_0RA1RA_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18486_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LE0LD_0RF1RC_1LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
