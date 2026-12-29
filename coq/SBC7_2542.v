(* SBC7_2542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2542_00 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RE1LA_0LG0LE_0RF0LB_1LB0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RD_1LE1RA_0RG0RE_0LF0RB_1RB0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2542_01 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2542_02 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RE1LA_1RC0RE_0RF0LE_1LB1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2542_03 : ~halts (TM_from_str "1RB0LD_0LC1LE_0RD1RC_1LA0RA_0LB0LF_1RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RE_0LD1LC_1RA0LA_0RB0RF_1LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2542_04 : ~halts (TM_from_str "1RB0LD_0LC1LE_1LA1RC_0LC0RE_1RF1RD_0RB0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2542_05 : ~halts (TM_from_str "1RB0LD_0LC1LE_1RA0LD_1LB1RF_1RF0RE_0RG---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2542_06 : ~halts (TM_from_str "1RB0LD_0LC1LE_1RD0LD_1LB0RD_1RF---_0RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2542_07 : ~halts (TM_from_str "1RB0LD_0LC1LE_1RF1LD_1LE0RC_0LB---_0RG0LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RE_1LF1RD_1RE0LC_0RB---_0LG0RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_2542_08 : ~halts (TM_from_str "1RB0LD_0LC1LE_1RF1RD_1LE1RC_0LB0RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2542_09 : ~halts (TM_from_str "1RB0LD_0LC1LF_0LA1RD_0RE1RC_1LC1RA_0RE0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2542_10 : ~halts (TM_from_str "1RB0LD_0LC1LF_0LA1RD_0RE1RF_1LC1RA_0RB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2542_11 : ~halts (TM_from_str "1RB0LD_0LC1LF_0LA1RD_0RE1RG_1LC1RA_---0RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_2542_12 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RD1RC_1LE0RA_1RB0LG_0LB0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_0LD1LC_1RE0LA_1LB0RG_0RB0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2542_13 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RE1RD_0RE1RF_1LF1RA_0LA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2542_14 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RF1RD_0RE1LG_1LA1RC_0LA0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
