(* SBC7_8309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8309_00 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8309_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8309_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RF_1LB0RG_1LB0LE_1RD---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8309_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RF_1LB0RG_1LB0LE_1RD---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8309_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RF_1LE0RG_1LB0LE_1RD---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8309_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1LF_1LB0RG_1LB0LE_---1RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_8309_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LB1LF_1LD0RB_1LA0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LF_1RB1RF_1RD0LB_1RA0RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_8309_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LB1LF_1LD0RB_1LA0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LF_1RB1RF_1RD0LB_1RA0RG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_8309_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LB1LF_1LD0RB_1LA1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LF_1RB1RF_1RD0LB_1RA1RG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_8309_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LB1LF_1LD1RC_1LA0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LF_1RB1RF_1RD1LC_1RA0RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_8309_10 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LB1LF_1LD1RC_1LA1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD1LF_1RB1RF_1RD1LC_1RA1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8309_11 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA1RE_0RB0RC_0RD0RG_1LC---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8309_12 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA1RE_0RB0RC_0RD1RG_1LC1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8309_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA1RF_0RE0LB_0RG1LC_1RE0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8309_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD---_1LE0LA_1RF1LE_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
