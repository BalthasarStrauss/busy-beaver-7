(* SBC7_18656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18656_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD---_1LA0RE_0RG0LF_1LA1RF_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18656_01 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0LD_0RE0RB_1RF0LG_0LE---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18656_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0LF_1LA0RF_0LD1RD_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18656_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0LF_1LA0RF_0LD1RD_0RC1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18656_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1RD_1LA0RF_0LD1RD_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18656_05 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1RD_1LA0RF_0LD1RD_0RC1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18656_06 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LC_1RE1RG_1LA0LF_1RA0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18656_07 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LF_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18656_08 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0LG_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18656_09 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD---_1LA0RE_1RG1LF_0RF0LD_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=00 d1a=1 *)
Lemma sbc7_18656_10 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RB_1RE0RG_1LF0RC_1LE0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0] [1] [0;1] [0;0] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=00 d1a=1 *)
Lemma sbc7_18656_11 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RB_1RE1RG_1LF0RC_1LE0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0] [1] [0;1] [0;0] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18656_12 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18656_13 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RG_1LA0RE_1RC1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18656_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RG_0RE0LD_1LF1RA_0LC---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
