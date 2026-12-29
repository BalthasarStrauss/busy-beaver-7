(* SBC7_2898.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2898) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2898_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1LE_1LA0LD_1RF1LA_0RA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2898_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RE_1LG0RE_1RF---_1LA0RB_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_2898_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RF_1LA1LE_1RB0LA_1LD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0RD1LF_1RA1RE_1LB0RA_1RD1LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2898_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD---_1LA1LD_1RF1RF_1LD0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2898_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD---_1RE0LG_1RF0LB_1LA1RA_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2898_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LF0RA_1LF0RE_0RG0LC_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RF0LA_1RF0LE_0LG0RC_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2898_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LF0RE_1LF0RE_0RG0LC_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RF0LE_1RF0LE_0LG0RC_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2898_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LG0RE_1RF0LB_1LG0RE_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RG0LE_1LF0RB_1RG0LE_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2898_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1LA0LC_1RF1LF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2898_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1LA0LC_1RF1LG_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2898_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1LA0LD_1RF1LF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2898_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1LA0LD_1RF1LG_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2898_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1RF1LE_0RF0LF_0RG0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2898_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_1LC0LD_0RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2898_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_1LC1LC_1RC0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
