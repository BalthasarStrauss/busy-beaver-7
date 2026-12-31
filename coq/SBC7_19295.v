(* SBC7_19295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19295_00 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0LE0LA_1RA1RF_0RG---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19295_01 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0LE0LA_1RA1RF_0RG---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19295_02 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RF0RE_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19295_03 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RG0RF_0LD---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19295_04 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RG0RF_0RG---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19295_05 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC1RD_0LE0LA_1RA1RF_0RG---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19295_06 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC1RD_0RE0LA_0RF0RE_1RA1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19295_07 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC1RD_0RE0LA_0RG0RF_0LD---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19295_08 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC1RD_0RE0LA_0RG0RF_0RG---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19295_09 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD1RE_0LA0RC_1RF0LB_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19295_10 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RF_0LA1LD_---0RC_1RG0LD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19295_11 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RE_0LA---_0RF0LA_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19295_12 : ~halts (TM_from_str "1RB1LA_0RC1LF_0LD1RF_1LE0RB_---1LB_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19295_13 : ~halts (TM_from_str "1RB1LA_0RC1LF_0LD1RF_1LE0RB_---1RF_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19295_14 : ~halts (TM_from_str "1RB1LA_0RC1LG_0LD1RG_1LE0RB_---1LF_1RA1RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
