(* SBC7_18502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18502_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD---_1RE1LG_1RF0RE_1LA0RD_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18502_01 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD1RE_0LA1LD_1RG0RF_---0RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18502_02 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD1RE_0LA1LD_1RG0RF_---0RC_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_0RF0LE_1LA1RC_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_0RF0LE_1LA1RC_0LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_05 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_0RF0LE_1LA1RC_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_0RF0LE_1LA1RE_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_0RF0LE_1LA1RE_0LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RD_0RF0LE_1LA1RE_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18502_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RC_0RF0LE_0LC0RD_1RG---_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RC_1RG0RE_0LF---_0LC0RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0RE0LC_1LB0RG_1LA0RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RD_0RF0LE_1LA1RE_0LA0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18502_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RD_0RF0LE_1LA1RE_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18502_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD---_1LA1RD_1RF1RG_0RA0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
