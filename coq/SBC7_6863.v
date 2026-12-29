(* SBC7_6863.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6863) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6863_00 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LE_1LE0RF_1LC0LE_1RA---_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6863_01 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0RA_0LE0RE_---1LF_1LB1LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_1LD0LA_0RE0LE_---1RF_1RB1RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6863_02 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0RA_0LE0RE_---1LF_1LB1LF_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_1LD0LA_0RE0LE_---1RF_1RB1RF_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6863_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD---_1RG0LE_0RF1RC_1LC1RD_0RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6863_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LF_0LC1RE_1RD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6863_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LF_0RE0RD_1LB---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6863_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LF_1LB0RE_0RD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6863_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LF_1LC0RE_0RD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6863_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LF_1LF0RE_1RD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6863_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LF_1RE0RD_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6863_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LF_1RE1RD_0LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6863_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0RF_1RG1RE_1LC1RD_---0LE_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_6863_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1RE_0LA0LE_1RA0LF_1RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_6863_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1RE_0LA0LE_1RA0LF_1RE1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_6863_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1RE_0LA0LE_1RA1LF_1RC0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [0;1;1] 15000%N. Qed.
