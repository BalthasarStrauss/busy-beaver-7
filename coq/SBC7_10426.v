(* SBC7_10426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10426_00 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD0RB_0LE0RA_1RF---_1LB0LD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10426_01 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1LE_1LB0LF_---1LF_0RA0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1RE_1RB0RF_---1RF_0LA0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10426_02 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1LE_1LB1RB_---1LF_0LA0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1RE_1RB1LB_---1RF_0RA0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10426_03 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1LE_1LB1RB_---1LF_0LG0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1RE_1RB1LB_---1RF_0RG0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10426_04 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1LE_1LB1RB_---1LF_0RA0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1RE_1RB1LB_---1RF_0LA0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10426_05 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0LC_1LE1LC_0LF0LD_1LA1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0RC_1RE1RC_0RF0RD_1RA1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10426_06 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RG_0RA0LE_0LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD0LG_0LA0RE_0RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10426_07 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF1RB_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_10426_08 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0LG_1LD1RE_1RB0LF_1LE1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD0RG_1RD1LE_1LB0RF_1RE1RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10426_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD---_1LF0LE_0LE1LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10426_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD---_1LF0LE_1RC1LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10426_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_0RB1RE_1LF0LC_---0LA_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10426_12 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_0RB1RE_1LF0LD_---0LA_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10426_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_0RD1RE_1LD1LF_---0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10426_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_0RF1RE_1LF0RG_---0LA_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
