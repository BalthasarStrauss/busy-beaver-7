(* SBC7_11211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11211_00 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_0RE0RA_1LD1RC_1LG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11211_01 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_0RE0RA_1LD1RC_1RG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11211_02 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_0RE0RA_1RC0LD_1LG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11211_03 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_0RE0RA_1RC0LD_1RG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11211_04 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_0RE0RA_1RC1RC_1LG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11211_05 : ~halts (TM_from_str "1RB1RD_0LC---_1LF0RD_0RE0RA_1RC1RC_1RG0LB_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11211_06 : ~halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE0RF_0LC0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11211_07 : ~halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE0RF_0LC0LC_1RG1LE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11211_08 : ~halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE0RF_0LC0LD_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11211_09 : ~halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE0RF_0LC0LE_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11211_10 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_1RE0LE_1RF1RC_1RA0RE_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11211_11 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_1RE0RB_1RF1RC_1RA0RE_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11211_12 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_1RE0RB_1RF1RC_1RA0RE_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11211_13 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_1RE0RB_1RF1RC_1RA0RE_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11211_14 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_1RE1LG_1RF1RC_1RA0RE_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
