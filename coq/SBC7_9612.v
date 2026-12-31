(* SBC7_9612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_00 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF0LC_0RB1RG_1LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_01 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF0LC_0RB1RG_1RG1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_02 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_1LF0LC_1RF0LG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_03 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_0LG0LA_1LF0LD_0RG1RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_1LA0LA_0LF0LG_0RB0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_05 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_1LG0LA_0LF0LC_0RB0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_06 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_1LG0LA_0LF0LC_0RB1RD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_07 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_1RB0LA_0LF0LG_0RB0RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_1RB0LA_0LF0LG_0RB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9612_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RB_1LF1LC_0RB0LE_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LB_1RF1RC_0LB0RE_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9612_10 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RB_1LF1LC_0RB1RC_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LB_1RF1RC_0LB1LC_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9612_11 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RE_0LG0RA_0RF---_1RD0LD_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_9612_12 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RF_1RA0LA_1LC0LA_0LD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LF_1LA0RA_1RC0RA_0RD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_9612_13 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RF_1RA1RA_1LC0LA_0LD0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LF_1LA1LA_1RC0RA_0RD0LG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_9612_14 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LF_---0LA_0LF0LC_0RB1RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
