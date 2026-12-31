(* SBC7_11083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11083_00 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1LE0RA_0LE0LF_1LG---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1RE0LA_0RE0RF_1RG---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11083_01 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1LE0RA_1LE0LF_1RA---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1RE0LA_1RE0RF_1LA---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11083_02 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1LE0RA_1LE0LF_1RC---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1RE0LA_1RE0RF_1LC---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11083_03 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1LE0RA_1LE0LF_1RC---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1RE0LA_1RE0RF_1LC---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11083_04 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1LE0RA_1LE1LF_1LG---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1RE0LA_1RE1RF_1RG---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11083_05 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1LE0RA_1LE1LF_1RG---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1RE0LA_1RE1RF_1LG---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11083_06 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1LE0RA_1LF---_0LA1LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1RE0LA_1RF---_0RA1RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11083_07 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LB0RD_1RE0LG_0RF0LB_1RC---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RB0LD_1LE0RG_0LF0RB_1LC---_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11083_08 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LD0LC_1RE0LB_1LC0RF_1RE0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RD0RC_1LE0RB_1RC0LF_1LE0LF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11083_09 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LD0LC_1RE0LB_1RF0RE_1LC0RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RD0RC_1LE0RB_1LF0LE_1RC0LE_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11083_10 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RB0RD_1LE0RA_1LE1LF_1LG---_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LB0LD_1RE0LA_1RE1RF_1RG---_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11083_11 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD0LA_1LE0RA_---1LF_0LB0LB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD0RA_1RE0LA_---1RF_0RB0RB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11083_12 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD0LA_1LE0RA_---1LF_0LB0RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD0RA_1RE0LA_---1RF_0RB0LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=01111 *)
Lemma sbc7_11083_13 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD0LA_1LE0RA_---1LF_1LB0LB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD0RA_1RE0LA_---1RF_1RB0RB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [1;0;1;1;0;1] [0;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_11083_14 : ~halts (TM_from_str "1RB1RC_1LA1LG_1RD0LA_1LE0RA_---1LF_1RE0LB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1LD0RA_1RE0LA_---1RF_1LE0RB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.
