(* SBC7_6584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6584_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6584_01 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0RE_0LE0RB_1RA0LF_1LD1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=010010 d1a=01001 *)
Lemma sbc7_6584_02 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0RE_1LE0RE_1RF0LC_---0RB_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_6584_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0RE_1LE1LB_1RF0LC_---0RB_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=011101 d1a=- *)
Lemma sbc7_6584_04 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LA_0LE0LC_0RB0LF_1LC---_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RA_0RE0RC_0LB0RF_1RC---_1RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_6584_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LA_0LE0LC_0RB1LF_1LC---_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RA_0RE0RC_0LB1RF_1RC---_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_6584_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LA_1LE0LC_1RD1LF_1LC---_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RA_1RE0RC_1LD1RF_1RC---_0LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_6584_07 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LA_1LE0LC_1RD1LF_1LC---_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RA_1RE0RC_1LD1RF_1RC---_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_6584_08 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LA_1LE0LC_1RD1LF_1LC---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RA_1RE0RC_1LD1RF_1RC---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6584_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LF_0LE0LD_0RF0LC_1LA---_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RF_0RE0RD_0LF0RC_1RA---_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_6584_10 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LF_0LE0LD_0RF0LC_1LA---_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RF_0RE0RD_0LF0RC_1RA---_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_6584_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LF_0LE0LD_0RF1LC_1LA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RF_0RE0RD_0LF1RC_1RA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_6584_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1LG_1LE0LC_1RD1LF_1LC---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1RG_1RE0RC_1LD1RF_1RC---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6584_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_0LF0LF_1LB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_0RF0RF_1RB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6584_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RA_0LE0LD_1RB0LF_1LB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LA_0RE0RD_1LB0RF_1RB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
