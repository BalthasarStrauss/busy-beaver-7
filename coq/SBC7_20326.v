(* SBC7_20326.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20326) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_20326_00 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LE0LD_0LB1LC_1RA0RG_1RB1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20326_01 : ~halts (TM_from_str "1RB1RF_1LC1RD_---0RB_1LE0RB_0LA1RE_1LG0LG_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_---0LB_1RE0LB_0RA1LE_1RG0RG_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20326_02 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LF_0RB0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20326_03 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20326_04 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RD0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20326_05 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RF0LD_1RE0LF_0RB0RG_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20326_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RF0LD_1RE0LF_0RB0RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_20326_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LF1LA_1LE0RE_1RF0RB_1RB0LG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20326_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RD0LB_1LC1RE_1RF---_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20326_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RC0RA_---1RD_1LG1LD_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20326_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB0RD_---0RE_1RF1RC_1LF0LG_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20326_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RD0LD_1RA0LA_0RB0RG_1LD---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20326_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_0LB0LG_1RA0RB_0RD0LE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20326_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1RD_1LF0RE_1RC1RG_---0LC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20326_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1RD_1LF0RE_1RC1RG_---0LC_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
