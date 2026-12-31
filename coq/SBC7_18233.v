(* SBC7_18233.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18233) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18233_00 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LG1LA_1RE---_1LA0RF_1RG0LE_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18233_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LG1LA_1RE0RB_1LA0RF_1RD0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18233_02 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LG1LA_1RE0RB_1LA0RF_1RD0LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18233_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RA1LA_1RE1LG_1LA0RF_1RD1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18233_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RA1LA_1RE1LG_1LF0RF_1RD1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18233_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RB1LA_1RE0LC_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18233_06 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RB1LA_1RE1LG_1LA0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18233_07 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RA1LD_0LE0RB_1LA1RG_1RD1RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18233_08 : ~halts (TM_from_str "1RB0LA_0LC1LC_0RG0LD_1RE1LA_0RF---_1LA1RC_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18233_09 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LF_1RE0LB_1LC0LD_1LE0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18233_10 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_0LE0RA_1RB0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18233_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_0LE0RA_1RF0LB_0RC0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18233_12 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RD---_1RC0LG_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18233_13 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD1RE_1LA0RB_0RF---_1LG1RC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18233_14 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA---_1RF0RG_1LA1LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
