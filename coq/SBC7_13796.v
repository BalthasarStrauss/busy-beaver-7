(* SBC7_13796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF0RG_0RA0RE_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13796_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RG_0RA0RE_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RG_0RA0RE_0LG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RG_0RA0RE_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RG_0RA0RE_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RC_1RF1RG_0RB0RE_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF0RG_0RA0RE_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF0RG_0RA0RE_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13796_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RG_0RA0RE_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
