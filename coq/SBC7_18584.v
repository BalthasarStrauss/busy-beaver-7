(* SBC7_18584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18584_00 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD0LG_1LA1RE_1RC0LF_0RD1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_01 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD0LG_1LA1RE_1RC0LF_1RD0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_02 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD0LG_1LA1RE_1RC0LF_1RD1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_03 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD0LG_1LA1RE_1RC1LF_0LE1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_04 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RE_0LE0RF_1RF0LB_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_05 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RE_0RB---_1RF0LB_0RC0RG_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_06 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RE_0RB0RF_1RF0LB_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RE_1LA---_0RF0LG_0LA0RB_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_08 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RE_1LA---_0RF0LG_0LA0RB_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18584_09 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RE_1RB0RF_1RF0LB_0RC1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18584_10 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_0LE0RE_1RB0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18584_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LD1RF_1RB---_0RG0LF_1RE0LB_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18584_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LF_1RE0RD_1LB1RG_1RD---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18584_13 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LF_0RA0RF_1LA---_1RD1LG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18584_14 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RE_1RA1RG_0RF1LA_1LG---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
