(* SBC7_5029.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5029) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_5029_00 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB1RE_1LC0LB_1RF1LF_0RG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB1LE_1RC0RB_1LF1RF_0LG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_5029_01 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB1RE_1LC0LB_1RF1LF_1RG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB1LE_1RC0RB_1LF1RF_1LG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5029_02 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD1RD_0RB1LE_0LD1LF_0LB1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD1LD_0LB1RE_0RD1RF_0RB1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_5029_03 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RA_0LE0RA_1LF1LE_0LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RD_1LD0LA_0RE0LA_1RF1RE_0RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5029_04 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_---0LF_1LC0LF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5029_05 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_0LF0LB_1LC---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5029_06 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1LF0LE_1RA0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5029_07 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1LF0LE_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5029_08 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RA0LF_1LE0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5029_09 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RA0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5029_10 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RD0LF_1LE0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5029_11 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RF0LE_1LA0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5029_12 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RF0LE_1LA0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5029_13 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RF0LE_1LD0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5029_14 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RG_1LE0RB_1RF0LE_1LF0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
