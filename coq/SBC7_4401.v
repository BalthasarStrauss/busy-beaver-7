(* SBC7_4401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4401_00 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RF1RD_0RB0RE_1LF---_0LG0RD_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4401_01 : ~halts (TM_from_str "1RB0LG_1LB1LC_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4401_02 : ~halts (TM_from_str "1RB0LG_1LB1LC_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4401_03 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD1RE_1LA---_0LF0RC_0RG0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD1LE_1RA---_0RF0LC_0LG0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4401_04 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD1RE_1LA---_0LF0RC_1LA0RA_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD1LE_1RA---_0RF0LC_1RA0LA_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4401_05 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD1RE_1LA---_1LF0RE_0RC0LD_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD1LE_1RA---_1RF0LE_0LC0RD_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=1 *)
Lemma sbc7_4401_06 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0LF_1LA0RE_1RD1RA_0LA0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD0RF_1RA0LE_1LD1LA_0RA0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4401_07 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RF_0RE1RD_1LF0RC_0LA---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4401_08 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RF_0RE1RD_1LF0RC_0LA---_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4401_09 : ~halts (TM_from_str "1RB0LG_1LB1RC_0LE1LD_0RA0LC_1LF0RD_0RF1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_0RE1RD_0LA0RC_1RF0LD_0LF1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4401_10 : ~halts (TM_from_str "1RB0LG_1LB1RC_0LE1LD_0RA0LC_1LF0RD_1RB1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_0RE1RD_0LA0RC_1RF0LD_1LB1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4401_11 : ~halts (TM_from_str "1RB0LG_1LB1RC_0LE1LD_0RA0LC_1LF0RD_1RE1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_0RE1RD_0LA0RC_1RF0LD_1LE1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4401_12 : ~halts (TM_from_str "1RB0LG_1LB1RC_0LF0RD_0RE---_1LC0RC_1RD1LA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_0RF0LD_0LE---_1RC0LC_1LD1RA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4401_13 : ~halts (TM_from_str "1RB0LG_1LB1RC_0LF1RD_0RE0LA_1LC0RC_1RD1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1LC_0RF1LD_0LE0RA_1RC0LC_1LD1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4401_14 : ~halts (TM_from_str "1RB0LG_1LB1RC_0RA1RD_0LE0RE_0LF0RB_1LA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
