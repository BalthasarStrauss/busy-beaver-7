(* SBC7_16840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_00 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LA1RF_0RC1LE_---0LF_0RG0LB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_01 : ~halts (TM_from_str "1RB1RD_0RC1LB_1RD1RE_1LB---_0RG0LF_0RC1LG_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_02 : ~halts (TM_from_str "1RB1RD_0RC1LD_0LD0RE_1RE0LG_0RF---_1LA1RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16840_03 : ~halts (TM_from_str "1RB1RD_0RC1LD_0LD0RG_1LE0RF_1RC1LA_0RC0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16840_04 : ~halts (TM_from_str "1RB1RD_0RC1LD_0LD0RG_1LE0RF_1RC1LA_0RC0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16840_05 : ~halts (TM_from_str "1RB1RD_0RC1LD_0LD0RG_1LE0RF_1RC1LA_0RC0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16840_06 : ~halts (TM_from_str "1RB1RD_0RC1LD_0LD1RF_1RE0LF_1LD---_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_07 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA0LD_0RG0LE_0RF1LA_0LA0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_08 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1LG_---0LE_0RF1LA_0LA0RB_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_09 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RD_0LG0LE_0RF1LA_0LA0RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_10 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RD_0RF0LE_0RF1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16840_11 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RD_0RF0LE_1RB1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_12 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RD_0RF0LE_1RB1LA_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_13 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RD_0RG0LE_1RF1LA_0RC---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16840_14 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RE_---0LE_0RF1LA_0LG0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
