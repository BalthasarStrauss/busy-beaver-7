(* SBC7_6725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6725_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LD0RE_1RA0LF_1LC0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6725_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LD0RE_1RA1LF_0RF0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6725_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LC_1LE0RE_1RA0RF_0LE0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6725_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1LD_0LB0RA_1RF0LD_0RA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD1RD_0RB0LA_1LF0RD_0LA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6725_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1LD_0LB0RA_1RF0LD_0RA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD1RD_0RB0LA_1LF0RD_0LA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6725_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1LD_0LB0RA_1RF0LD_0RA0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD1RD_0RB0LA_1LF0RD_0LA0RC_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6725_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1LD_0LB0RA_1RF0LD_1LA0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD1RD_0RB0LA_1LF0RD_1RA0RC_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6725_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1LD_0RE1RF_1RA0LB_0LB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6725_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1LD_0RE1RF_1RA0LB_0LB0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6725_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LC0LB_1RA1LF_0RC1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6725_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LC0LB_1RA1LF_0RD1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6725_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LC0LD_1RA1LF_0RC1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6725_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LC0LD_1RA1LF_0RD1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6725_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LC0LD_1RA1RF_0LB1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6725_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE1RD_0RA1LE_0LF0LE_1RG1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
