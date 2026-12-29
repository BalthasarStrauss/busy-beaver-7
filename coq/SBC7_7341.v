(* SBC7_7341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7341_00 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1LB1RF_0LA1RE_0RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7341_01 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1LB1RF_0LA1RE_0RC0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7341_02 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1LB1RF_0LA1RE_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7341_03 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1LB1RF_0LA1RE_0RC1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7341_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1LC_0LA1RF_---1LB_1RG0RG_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7341_05 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1LC_0LA1RF_---1RD_1RG0RG_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7341_06 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1LC_0LB1RF_1RG1LA_0RE0RD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7341_07 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RB_1LB0RF_1LG1LD_0RB0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7341_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_0RE0RB_0RF1LG_1LA---_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7341_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_0RE0RB_1RF1LG_0LE---_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7341_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_1LB0RB_0LG1LF_0RB0LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_7341_11 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_1LB0RB_0LG1LF_1LG0LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7341_12 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_1LB1RF_0LA1LB_0RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7341_13 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_1LB1RF_0LA1LB_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7341_14 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RC_1LB1RF_0LA1LB_0RC0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
