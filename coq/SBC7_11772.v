(* SBC7_11772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_11772_00 : ~halts (TM_from_str "1RB1RE_1LC1LC_0LE1LD_0RA1RG_1RF0LB_1RD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_11772_01 : ~halts (TM_from_str "1RB1RE_1LC1LC_0LE1LD_0RA1RG_1RF0LB_1RD---_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11772_02 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LE1LD_0RA0RG_1RF0LB_1RD0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_11772_03 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LF0RD_1RE1RD_0RB0RG_1LA0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11772_04 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LE0LD_0RA1RC_1RG0RF_0LB---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_11772_05 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LE1RB_0LG0RE_1RF0LB_1RG---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11772_06 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LG1LA_0LB0RA_0RD0RF_1LD---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11772_07 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LG1LA_0LB0RA_0RD0RF_1LD---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11772_08 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RA1LA_1RA0LB_1RC1RF_0RA0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=100110 d1a=11 *)
Lemma sbc7_11772_09 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RB1LB_0LG0LE_1RF1RF_0RA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_1LB1RB_0RG0RE_1LF1LF_0LA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=111110 d1a=11111 *)
Lemma sbc7_11772_10 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RB1LB_0LG0RA_---1RF_0RA0LE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_1LB1RB_0RG0LA_---1LF_0LA0RE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;0;0] [1;1;1;1;1;0] [0;1;1;0;1;1] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=111110 d1a=11111 *)
Lemma sbc7_11772_11 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RB1LB_0LG0RA_---1RF_0RA0RA_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_1LB1RB_0RG0LA_---1LF_0LA0LA_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;0;0] [1;1;1;1;1;0] [0;1;1;0;1;1] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=111101 d1a=1111 *)
Lemma sbc7_11772_12 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RB1LB_0LG0RA_---1RF_1LE0RA_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_1LB1RB_0RG0LA_---1LF_1RE0LA_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11772_13 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RF0LD_1LE1RG_0LF0LF_1LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_1LF0RD_1RE1LG_0RF0RF_1RB0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11772_14 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RF1LA_1LC0RE_0RG0LB_1RD1RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
