(* SBC7_5236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5236_00 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LE_0RE0LA_0LF1LC_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RE_0LE0RA_0RF1RC_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5236_01 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LE_0RE0LA_0LF1RD_1RB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RE_0LE0RA_0RF1LD_1LB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0110 d1a=01 *)
Lemma sbc7_5236_02 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LF_0RE1LG_---1RA_0LA0LG_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RF_0LE1RG_---1LA_0RA0RG_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;1;0] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0110 d1a=01 *)
Lemma sbc7_5236_03 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LF_0RE1LG_---1RA_0LA1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RF_0LE1RG_---1LA_0RA1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;1;0] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0110 d1a=01 *)
Lemma sbc7_5236_04 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LF_0RE1LG_---1RA_0LA1LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RF_0LE1RG_---1LA_0RA1RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;1;0] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_5236_05 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1RG_1LE1LF_1RE0LD_1RC0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5236_06 : ~halts (TM_from_str "1RB0RC_1LB0RA_0RD---_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_5236_07 : ~halts (TM_from_str "1RB0RC_1LB0RA_0RD0RG_1RE1LF_1LD0LG_1LG---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_0LD0LG_1LE1RF_1RD0RG_1RG---_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5236_08 : ~halts (TM_from_str "1RB0RC_1LB0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5236_09 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD0LG_1LE1LA_1LF0LD_0LA1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD0RG_1RE1RA_1RF0RD_0RA1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5236_10 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD0LG_1LE1LA_1LF0LD_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD0RG_1RE1RA_1RF0RD_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5236_11 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD0LG_1LE1LA_1LF0LD_1RD1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD0RG_1RE1RA_1RF0RD_1LD1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5236_12 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LA_1LF0LD_0LA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RA_1RF0RD_0RA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5236_13 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LA_1LF0LD_0LG1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RA_1RF0RD_0RG1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5236_14 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LA_1LF0LD_0RC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RA_1RF0RD_0LC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
