(* SBC7_10587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10587_00 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LG_1RA0RE_0RA0RF_0LG---_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10587_01 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LG_1RA1RE_0RA0RF_0LG---_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10587_02 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LG_1RA1RE_0RA1RF_0LC---_0LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10587_03 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0LG_1RA1RE_0RA1RF_0LC---_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_10587_04 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10587_05 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_1RG0LE_0RG1RF_0RD---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_10587_06 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1RA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1LA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=1101 *)
Lemma sbc7_10587_07 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LA_0RE0RA_1LF0LE_1LC0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=1101 *)
Lemma sbc7_10587_08 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LA_1LC0RA_1LF0LE_1LC0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10587_09 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LE_0LC---_0RA1LF_1LA0LG_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10587_10 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LE_0LC---_0RA1LF_1LA0LG_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10587_11 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0LE_0LC---_0RA1LF_1LA0LG_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_10587_12 : ~halts (TM_from_str "1RB1RA_1RC0RE_1RD0RG_1LD0LE_0LA1LF_1LA0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10587_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0LE_1LF1LC_1LB1LC_0RA0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_10587_14 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0LE_1LF1LC_1LB1RC_0RA0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
