(* SBC7_18377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18377_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_0LG0RF_0RB---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18377_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_0LG0RF_0RB---_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1LD0RF_0RB---_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE1RG_1LD0RF_0RB---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18377_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE0LF_0RF0RE_0LG0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18377_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE0LF_0RF0RE_0LG0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LF_1RE1RG_0RF0RE_0LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LB_0LG0RF_0RB---_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18377_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LB_0RG0RF_0RB---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LB_1RB0RF_0RB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LC_0LG0RF_0RB---_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18377_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LC_0RG0RF_0RB---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18377_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LC_1RB0RF_0RB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LG_0LG0RF_0RB---_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18377_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE0LG_1RB0RF_0RB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
