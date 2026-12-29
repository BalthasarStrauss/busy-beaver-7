(* SBC7_7775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7775_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RF1LD_1LE0LG_0LB0LD_0LB1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LF1RD_1RE0RG_0RB0RD_0RB1LF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7775_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RF1LD_1LE1LG_0LB0LD_0LB1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LF1RD_1RE1RG_0RB0RD_0RB1LF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_7775_02 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LE0LD_1RE1LG_0RF0LA_1RA1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LB_0RE0RD_1LE1RG_0LF0RA_1LA1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7775_03 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7775_04 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7775_05 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG1RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG1LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7775_06 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LE1LD_0RB0LC_1RD1LF_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RE1RD_0LB0RC_1LD1RF_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7775_07 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LE1LD_0RB0LG_1RD1LF_0LD1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RE1RD_0LB0RG_1LD1RF_0RD1LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7775_08 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LE1RD_0RB0LC_1RB1LF_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RE1LD_0LB0RC_1LB1RF_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7775_09 : ~halts (TM_from_str "1RB1LC_1LC0RC_0LE1RD_0RB0LC_1RD1LF_0LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_0RE1LD_0LB0RC_1LD1RF_0RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7775_10 : ~halts (TM_from_str "1RB1LC_1LC0RC_0RF0LD_1LE1LG_1RF1RA_0LE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7775_11 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RG1LD_0LE1RE_1RF0LB_1LA0LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_1LG1RD_0RE1LE_1LF0RB_1RA0RB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7775_12 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RG1LD_0LE1RE_1RF0LB_1LA1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_1LG1RD_0RE1LE_1LF0RB_1RA1RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7775_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE0RD_1RC1LC_0LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE0LD_1LC1RC_0RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7775_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE0RD_1RC1LC_0LF0RA_1LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE0LD_1LC1RC_0RF0LA_1RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
