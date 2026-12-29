(* SBC7_5649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_5649_00 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE1RD_0RC1RF_1LA---_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5649_01 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE1RD_0RC1RF_1LA---_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5649_02 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE1RD_0RC1RF_1LB---_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5649_03 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA1LD_0LE0RC_1LF---_1LG0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA1RD_0RE0LC_1RF---_1RG0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_5649_04 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RB1RA_1LE0RC_1LE1LF_1LG---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LB1LA_1RE0LC_1RE1RF_1RG---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5649_05 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LB_0RE0LE_1LF0RC_1LA---_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1RB_0LE0RE_1RF0LC_1RA---_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5649_06 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LC_0RE0LE_1LF0RC_1LA---_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1RC_0LE0RE_1RF0LC_1RA---_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5649_07 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1RD_0RE0LE_1LF0RC_1LA---_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1LD_0LE0RE_1RF0LC_1RA---_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5649_08 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RE0RA_0RB---_1RA0LF_1LE0LF_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5649_09 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE1RA_1LC0RE_1LG0LF_1LC0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5649_10 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE1RA_1LC0RE_1LG0LF_1LC0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_5649_11 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE1RA_1LC0RE_1RG0LF_1LC0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_5649_12 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE1RA_1LC0RE_1RG0LF_1LC0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_5649_13 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LF0RA_1RE0LC_0LD---_1LG0RB_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_5649_14 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LF0RA_1RE0LC_1LD---_1LG0RB_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.
