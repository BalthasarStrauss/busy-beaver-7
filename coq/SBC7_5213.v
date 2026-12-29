(* SBC7_5213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5213_00 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5213_01 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5213_02 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5213_03 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD0LD_1LE1RF_1LA1LG_0RE1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5213_04 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD1RC_1LD1LE_1LA0LF_0LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_0LD1LC_1RD1RE_1RA0RF_0RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5213_05 : ~halts (TM_from_str "1RB0RC_1LA0RD_0RD1RC_1LE1LF_1LD---_1LA0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_0LD1LC_1RE1RF_1RD---_1RA0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5213_06 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LB1LA_1LE1RA_1LF1LG_1LB0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_1RB1RA_1RE1LA_1RF1RG_1RB0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5213_07 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LD0LC_1LE0RE_1LA0RF_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_1RD0RC_1RE0LE_1RA0LF_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5213_08 : ~halts (TM_from_str "1RB0RC_1LA0RD_1RA1LA_1LE1RA_1LF1LG_1LB0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LD_1LA1RA_1RE1LA_1RF1RG_1RB0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5213_09 : ~halts (TM_from_str "1RB0RC_1LA0RD_1RF1RD_0LE1RG_0LC1LE_1RD---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5213_10 : ~halts (TM_from_str "1RB0RC_1LA0RE_---0LD_1LB1LG_1LF1RE_1LD1RB_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_---0RD_1RB1RG_1RF1LE_1RD1LB_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5213_11 : ~halts (TM_from_str "1RB0RC_1LA0RE_---0LD_1LE0LF_1LF0RG_1LA1RC_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_---0RD_1RE0RF_1RF0LG_1RA1LC_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5213_12 : ~halts (TM_from_str "1RB0RC_1LA0RE_---0LD_1LE0LF_1LF0RG_1LA1RC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_---0RD_1RE0RF_1RF0LG_1RA1LC_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5213_13 : ~halts (TM_from_str "1RB0RC_1LA0RE_---0LD_1LE0LF_1LF0RG_1LA1RC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_---0RD_1RE0RF_1RF0LG_1RA1LC_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5213_14 : ~halts (TM_from_str "1RB0RC_1LA0RE_---0LD_1LE0LF_1LF1RG_1LA1RC_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LE_---0RD_1RE0RF_1RF1LG_1RA1LC_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
