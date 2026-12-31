(* SBC7_12172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12172_00 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LC0LD_1LE1LA_1LF0RA_1RE0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RC_1RC0RD_1RE1RA_1RF0LA_1LE0RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_12172_01 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RA_1LB1LE_---1LF_0LG0RG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD0LA_1RB1RE_---1RF_0RG0LG_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12172_02 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD0RF_---0LE_1LG1LA_1RG0LB_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD0LF_---0RE_1RG1RA_1LG0RB_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_12172_03 : ~halts (TM_from_str "1RB1RF_1RC1LC_1RD0LE_0LC1LD_1RF0LB_1RG0RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=111011 d1a=111 *)
Lemma sbc7_12172_04 : ~halts (TM_from_str "1RB1RF_1RC1LC_1RD0LF_1RE0RG_1RF0RA_1LB0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [1;1;1;0;1;1] [0;1;1;0;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12172_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0LF0RE_0RG0LB_1RG0RC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12172_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0LF0RE_0RG0LB_1RG1LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12172_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0LF0RE_0RG0LB_1RG1RC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12172_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0LG1RE_0RA1LE_1RD0LB_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12172_09 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0RA1RE_0LF0LD_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12172_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_0RA1RE_0LF0LD_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12172_11 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_1RA1LE_0LB1LF_0RA0RG_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12172_12 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_1RE0LB_1RA1LE_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12172_13 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_1RE1LD_0RA1LF_0RG0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12172_14 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB---_1RE1LD_0RA1LF_0RG0LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
