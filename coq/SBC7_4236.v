(* SBC7_4236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4236_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_0LG0LE_---0LF_1LD0RC_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4236_01 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_0LG0LE_---0LF_1LD0RF_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4236_02 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LG0LE_---0LF_1LD0RC_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4236_03 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LG0LE_---0LF_1LD0RC_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4236_04 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LG0LE_---0LF_1LD0RF_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4236_05 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_1LG0LE_---0LF_1LD0RF_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4236_06 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RA_1RC0LE_1LG1LF_1LA0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LA_1LC0RE_1RG1RF_1RA0RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4236_07 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_---0LE_1LA1LE_0LD1LG_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_---0RE_1RA1RE_0RD1RG_0LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4236_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4236_09 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4236_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0RG0LE_1LA1LE_0LD1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0LG0RE_1RA1RE_0RD1RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4236_11 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_1RG0LE_1LA1LE_0LD1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_1LG0RE_1RA1RE_0RD1RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4236_12 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RE_1LA1LC_0RF0LC_0LA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4236_13 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RE_1LA1LC_0RF0LC_0LA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4236_14 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RE_1LA1RC_1LD0RA_0LG0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.
