(* SBC7_13948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13948_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RC_0LA0LF_0RC0LD_0RA---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13948_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RC_0LA0RF_0RC0LD_---1LA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RA_1RF0LB_0RD---_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RA_1RF0LB_0RD---_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RA_1RF0LB_0RD0LE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RF_1RF0LB_0RD---_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LA0RF_1RF0LB_0RD---_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13948_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_0LE0RA_1RB0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_1LA---_1RF0LB_1RB0RF_0LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_1LA---_1RF0LB_1RB0RF_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13948_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_1LA---_1RF0LB_1RB0RF_0LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13948_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RE_1RD1LA_1RF0LF_0RC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13948_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA---_0RC0LB_1RG0RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13948_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA---_0RC0LB_1RG1RD_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13948_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA---_0RC0LD_1LF1RB_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
