(* SBC7_15156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15156_00 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA---_0RE0RA_0LF0LE_0LA1RF_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15156_01 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RA_1LE1RF_1RC0LD_0LB0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15156_02 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RA_1LE1RF_1RC0LD_1LE0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15156_03 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD---_0RE0RA_1RA0LF_1LE1RF_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=01110 d1=01010 d1a=- *)
Lemma sbc7_15156_04 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RA_0LE0RB_1LF0LB_1LB1LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;1;1;1;0] [0;1;0;1;0] [1;0;1;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15156_05 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RB0LF_0RC1LG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15156_06 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0LA1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15156_07 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0LG0LA_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15156_08 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RA1LF_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15156_09 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RA1LF_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15156_10 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RA1LF_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15156_11 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RC0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15156_12 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RC1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15156_13 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RC1LG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15156_14 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_1LG0LA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
