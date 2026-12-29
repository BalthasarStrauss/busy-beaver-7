(* SBC7_5756.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5756) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5756_00 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RD1RA_1RF0RD_1RC1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5756_01 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RD1RA_1RF0RF_1RA1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5756_02 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RE1RA_1RF0RD_1RA1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5756_03 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RE1RA_1RF0RF_1RA1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5756_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RE1RA_1RF0RF_1RA1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5756_05 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1LC_1RE1RA_1RF0RF_1RC1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_5756_06 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1RD_1LE---_1RA0LF_1LB0LF_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_5756_07 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LD1RD_1LE---_1RA0LF_1LB1LG_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101000 d1=100100 d1a=1 *)
Lemma sbc7_5756_08 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LF0RD_0RE---_1LB1RA_1LD0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_0RF0LD_0LE---_1RB1LA_1RD0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5756_09 : ~halts (TM_from_str "1RB0RE_0LC0RG_0LG1LD_0RA---_0RF0LB_1LC1LG_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_0RG1RD_0LA---_0LF0RB_1RC1RG_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5756_10 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1RC_1LE1RA_0LF---_1RG0LG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5756_11 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RD1RD_1LA0LB_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5756_12 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5756_13 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LG_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5756_14 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LA1RD_1RE0RF_1RF1LB_0RB---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
