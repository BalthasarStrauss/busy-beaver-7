(* SBC7_639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_639_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE0RC_0LC0LE_0RG0RA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE0LC_0RC0RE_0LG0LA_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_639_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE0RG_0LC0LE_0RD0RA_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE0LG_0RC0RE_0LD0LA_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_639_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1LF_0LC0LE_0RG0RA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE1RF_0RC0RE_0LG0LA_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_639_03 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0LC0LG_1RD1RA_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_639_04 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0LC0LG_1RD1RA_0RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_639_05 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0LC0LG_1RD1RA_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_639_06 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0LC0LG_1RD1RA_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_639_07 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0LC1LB_1RD0LG_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_639_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0LC1LB_1RD1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_639_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RA_0LC1LB_1RD1LG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_639_10 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RG_0LC0LE_0RD0RA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE1LG_0RC0RE_0LD0LA_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_639_11 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RG_0LC0LE_0RD0RA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE1LG_0RC0RE_0LD0LA_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_639_12 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RG_0LC0LE_0RG0RA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE1LG_0RC0RE_0LG0LA_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_639_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1RG_0LC0LE_0RG0RA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE1LG_0RC0RE_0LG0LA_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_639_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0RD_0LB0LE_1LD0RE_1RA1RG_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0LD_0RB0RE_1RD0LE_1LA1LG_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
