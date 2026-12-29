(* SBC7_5670.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5670) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5670_00 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0LA_1RG1LE_1LG1LF_0RA---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0RA_1LG1RE_1RG1RF_0LA---_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5670_01 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0LA_1RG1LE_1LG1LF_0RB---_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0RA_1LG1RE_1RG1RF_0LB---_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5670_02 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD1RG_1RF1LE_1LC1LD_0RE0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD1LG_1LF1RE_1RC1RD_0LE0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5670_03 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD1RG_1RF1LE_1LC1RF_0RE0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD1LG_1LF1RE_1RC1LF_0LE0RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5670_04 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LA1LE_0LG0RE_1RF0LD_1LB1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_1RA1RE_0RG0LE_1LF0RD_1RB1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5670_05 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LA1RD_0RF0LE_1LF0LG_1LC0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RC_1RA1LD_0LF0RE_1RF0RG_1RC0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5670_06 : ~halts (TM_from_str "1RB0RD_1RC0LC_1LD1RE_0LG0LE_0RF1LF_0LA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_5670_07 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD0LF_1LE0LC_1RG0LD_0LB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_5670_08 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD0LF_1LE1RF_1RG0LD_0LB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5670_09 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LA0RE_1LB0LF_1RF---_1LG0RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5670_10 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LA1RF_1LE0LA_1LB---_0RC1RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5670_11 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LA1RF_1LE0LA_1LB---_0RC1RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5670_12 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1LE_1LF0LG_1RA1RF_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5670_13 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1LE_1LF0LG_1RA1RF_1LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5670_14 : ~halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1LE_1LF0LG_1RA1RF_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
