(* SBC7_9611.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9611) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9611_00 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0LA_1LC1RB_---1LF_1LG1RC_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9611_01 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0LA_1LC1RB_---1LF_1RG0LD_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9611_02 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD0LA_1LC1RB_---1LF_1RG1RC_1RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_9611_03 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RF_1RA0LA_0LF0RC_0RG0LA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_9611_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_0LD0RF_1RA1RE_0LF0RC_0RG0LA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_9611_05 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD---_1LA0RA_0LF1RF_0RG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_0LD---_1RA0LA_0RF1LF_0LG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_9611_06 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD0RE_1LA0RG_1LF1RC_0LA0LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_9611_07 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD0RE_1LB0RG_1LF1RC_0LA0LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_9611_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD---_1LG1RB_0LF1RF_0RD0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD---_1RG1LB_0RF1LF_0LD0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9611_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0LC_1RB0LC_1RF0RB_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9611_10 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0LF_---0RB_1LF0RG_0LG0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0RF_---0LB_1RF0LG_0RG0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9611_11 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0LF_---0RB_1LF0RG_0LG0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0RF_---0LB_1RF0LG_0RG0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9611_12 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0LG_0RG0LA_1RF0LC_0RA1LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9611_13 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF0LC_0RB0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9611_14 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF0LC_0RB1RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
