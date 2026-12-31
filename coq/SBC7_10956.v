(* SBC7_10956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10956_00 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RE1LD_0LC0LF_0RA0RE_0RG1LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10956_01 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RE1LD_0LC0LF_0RA0RE_0RG1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10956_02 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RE1LD_0LC0LF_0RA0RE_0RG1RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10956_03 : ~halts (TM_from_str "1RB1RC_0LC1RF_1RE1LD_1LE0LB_0RA1LB_0LF0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LF_1LE1RD_1RE0RB_0LA1RB_0RF0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_10956_04 : ~halts (TM_from_str "1RB1RC_0LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_10956_05 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RD0RD_1LE0RG_0LF---_1LA0LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10956_06 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RD1LB_0LE0RF_1RF0LB_0RA---_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10956_07 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RD1LB_0LE0RF_1RF1LC_0RA---_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10956_08 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RF1RD_1LE0LC_1RF0LD_1RA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10956_09 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RF1RD_1LE0LC_1RF0LD_1RA0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10956_10 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10956_11 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10956_12 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LE1LD_0RA0LF_0RD0LB_1RE0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_10956_13 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RE0LD_1RC1LF_0RF---_1LB0RA_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LG_1LE0RD_1LC1RF_0LF---_1RB0LA_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10956_14 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RE1LD_0LB0LF_0RF---_0RA0RE_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
