(* SBC7_7768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_00 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_0LG0RF_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_01 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_0RB0RF_1RG---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_02 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_1RB0RF_1RG---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_03 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_1RF0RE_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_04 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_1RF0RE_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_05 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_1RF0RE_0RC1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_06 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_1RF0RE_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_07 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_1RF0RE_0RC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_7768_08 : ~halts (TM_from_str "1RB1LC_1LC0LE_0RD0RA_1RE1RC_0LF0LG_1LB1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RE_0LD0LA_1LE1LC_0RF0RG_1RB1RF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_7768_09 : ~halts (TM_from_str "1RB1LC_1LC0LE_1LF0LD_0RA0RG_1RG1LC_0LE---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7768_10 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD0RA_1LE1RC_---0LF_1LB1LG_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD0LA_1RE1LC_---0RF_1RB1RG_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7768_11 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD0RA_1LE1RC_---0LF_1LB1LG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD0LA_1RE1LC_---0RF_1RB1RG_0LG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_12 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD0RA_1LE1RC_---0LF_1LB1LG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD0LA_1RE1LC_---0RF_1RB1RG_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7768_13 : ~halts (TM_from_str "1RB1LC_1LC0LE_1RD0RA_1LE1RC_---0LF_1LB1LG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RE_1LD0LA_1RE1LC_---0RF_1RB1RG_1RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7768_14 : ~halts (TM_from_str "1RB1LC_1LC0LF_0RD0LD_1RE0LA_1RB1LF_---0RG_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
