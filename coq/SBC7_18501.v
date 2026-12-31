(* SBC7_18501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18501_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1RB0LC_0RB0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18501_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1RB0LC_0RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18501_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1RB0LC_0RB1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18501_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1LG1LE_1RB1LG_0RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18501_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1RG1LE_1LF0LC_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_18501_05 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RF_1RG1LE_1RB0LC_0RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18501_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_0LF1LA_0RB0RG_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18501_07 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_0LF1LA_0RB0RG_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18501_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB0RG_0RD1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18501_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB0RG_1RB1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18501_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB0RG_1RC1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_18501_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB0RG_1RF1RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18501_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB1RG_0RD1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18501_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB1RG_1RB1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_18501_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RE_1LF1LA_0RB1RG_1RF1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.
