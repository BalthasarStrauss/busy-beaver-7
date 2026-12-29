(* SBC7_1881.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1881) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1881_00 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1LA_1LF0LE_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1RA_1RF0RE_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1881_01 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1LG_1LF0LE_0LG---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1RG_1RF0RE_0RG---_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1881_02 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1LG_1LF0LE_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1RG_1RF0RE_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1881_03 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1RA_1LF0LE_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1LA_1RF0RE_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1881_04 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1RB_1LF0LE_0LG---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1LB_1RF0RE_0RG---_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1881_05 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1RB_1LF0LE_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1LB_1RF0RE_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_1881_06 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RF_1LE---_0LA0LB_1RB0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LF_1RE---_0RA0RB_1LB0LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1881_07 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RF_0LE0RA_1RB0LB_0RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1881_08 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RF_0LE0RB_1RB1LD_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1881_09 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RF_0LE0RB_1RB1LD_0RD1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1881_10 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RF_0LE0RB_1RB1RC_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1881_11 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RF_0LE0RB_1RB1RC_0RD1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1881_12 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RG_0LE0RB_0RF1LD_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1881_13 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RG_0LE0RB_0RF1RC_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_1881_14 : ~halts (TM_from_str "1RB0LC_0RC0LC_1RD0RG_1LE0LA_1LF0LE_0LA1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1LD0LG_1RE0RA_1RF0RE_0RA1LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.
