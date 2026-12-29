(* SBC7_2209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=000101 d1a=- *)
Lemma sbc7_2209_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_0RF1LE_1RB0RE_0RC---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_0LF1RE_1LB0LE_0LC---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1;0;1] [0;0;0;1;0;1] [1;1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2209_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_1RE0LE_0RF0RF_0RA1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_1LE0RE_0LF0LF_0LA1LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=0110 d1a=011 *)
Lemma sbc7_2209_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RD_1LG0LE_0RA1RF_0RE1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;1;1;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2209_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RG_---1RE_1LF0RG_1RG1LF_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2209_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LA_---1RE_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=010101 d1=011001 d1a=- *)
Lemma sbc7_2209_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LA_1RE0LE_1RG0RF_0RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RA_1LE0RE_1LG0LF_0LA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1;0;1] [0;1;1;0;0;1] [1;1;1;1;1;1] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2209_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LD_---1RE_1LF0RG_1RG1LF_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2209_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LD_0LG1LE_---0LF_0LA1RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RD_0RG1RE_---0RF_0RA1LG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2209_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LD_0LG1LE_---0LF_0LA1RG_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RD_0RG1RE_---0RF_0RA1LG_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2209_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LF_1RB1LE_0LE0RD_---0LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RF_1LB1RE_0RE0LD_---0RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2209_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LF_1RB1LE_0LG0LF_---0RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RF_1LB1RE_0RG0RF_---0LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_2209_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LG_---1LE_1RE0RF_0RA1RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RG_---1RE_1LE0LF_0LA1LE_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2209_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LG_---1RE_1LF0RG_1RG1LF_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2209_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1RF_---0RE_0RA1RC_0LG0LE_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2209_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1RF_---0RE_0RA1RC_0LG0RE_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
