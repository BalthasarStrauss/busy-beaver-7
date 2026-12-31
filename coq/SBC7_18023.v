(* SBC7_18023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18023_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD1RF_1LE0RB_0LC0LA_1LE1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18023_01 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD---_0LA1RE_1LA1RF_0RA0RG_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18023_02 : ~halts (TM_from_str "1RB0LD_1RC1RD_1RD---_0LA1RE_1LA1RF_0RA0RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF0LG_0RA0RE_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF0RG_0RA0RE_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF0RG_0RB0RE_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RG_0LE0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA---_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0LF_1LA1RD_1RF0LG_0RA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RF_1LA1RD_1RF---_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD---_1LA1RD_1RF1RG_1LA0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RG_0LE0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF0RG_0RA0RE_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_1LA1RD_1RF---_0RB0RG_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18023_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_1LA1RD_1RF1LG_0RB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
