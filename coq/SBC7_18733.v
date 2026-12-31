(* SBC7_18733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18733_00 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1LG_1LE1RF_0LF1RA_1RC1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18733_01 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RG_1RE0RA_0LA1LD_1LE0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C A [1] [0] [0;1] [0] [1;0;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18733_02 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD1RG_1RC1RE_---0LA_1LA1RF_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18733_03 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD---_1LE0RE_0RG0LF_1LA0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18733_04 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD---_1LE0RE_0RG0LF_1LA0LF_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18733_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB---_1RE0RC_1LA0RF_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18733_06 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB---_1RE1RC_1LA0RF_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18733_07 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0LC_0RE---_1RF0RD_0LG1RB_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18733_08 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RE_0RE0RG_1LF1RA_0LA1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18733_09 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE0LB_1LA0LC_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18733_10 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE0LB_1LA0LC_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18733_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE0LB_1LA1RB_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18733_12 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE0LB_1LA1RB_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18733_13 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE1RE_1LA0LC_0LG---_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18733_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RA_1RE1RE_1LA0LC_0LG---_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
