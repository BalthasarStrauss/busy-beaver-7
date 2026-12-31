(* SBC7_12421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12421_00 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD1LD_1LE0LC_1LF0RA_1RE---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD1RD_1RE0RC_1RF0LA_1LE---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12421_01 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD1LD_1LE0LC_1LF0RA_1RE---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD1RD_1RE0RC_1RF0LA_1LE---_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12421_02 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LE1LD_1LC0LC_1LF0RG_1RE---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RE1RD_1RC0RC_1RF0LG_1LE---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12421_03 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12421_04 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LF0RD_1RA0RE_1RC0LC_1LE1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12421_05 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LF0RD_1RA0RE_1RC0LC_1LE1RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12421_06 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LF1LD_0RE0LC_1RA0LB_1LE0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RF1RD_0LE0RC_1LA0RB_1RE0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12421_07 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0RD_1RE0LB_1RF0RE_0RB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12421_08 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RE0LD_0LB0RB_1RA0RF_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12421_09 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1LD_0LE1RG_1LC0LB_0RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12421_10 : ~halts (TM_from_str "1RB1RG_1LC1RC_---1LD_1LE1LG_1LF0RF_1RA0LD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_---1RD_1RE1RG_1RF0LF_1LA0RD_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12421_11 : ~halts (TM_from_str "1RB1RG_1LC1RC_0LA0LD_1LE1LC_1RF0LD_0RB0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12421_12 : ~halts (TM_from_str "1RB1RG_1LC1RC_0LA0LD_1LE1LC_1RF1RD_0RB0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12421_13 : ~halts (TM_from_str "1RB1RG_1LC1RC_0LD1RC_1LF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12421_14 : ~halts (TM_from_str "1RB1RG_1LC1RC_0LD1RC_1RF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
