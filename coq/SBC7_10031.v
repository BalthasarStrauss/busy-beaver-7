(* SBC7_10031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10031_00 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1LA1LE_0RA0RA_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_---0RD_1RA1RE_0LA0LA_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10031_01 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1LA1LE_0RD0RA_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_---0RD_1RA1RE_0LD0LA_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10031_02 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1LA1LE_0RG0RA_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_---0RD_1RA1RE_0LG0LA_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10031_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1LA1LE_1RD0RA_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_---0RD_1RA1RE_1LD0LA_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10031_04 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LD1LD_1RE0LB_1RG1RF_---0RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10031_05 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LE0LD_1LC1LG_1LF0RF_1RE1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0RE0RD_1RC1RG_1RF0LF_1LE1LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10031_06 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0LD_1LB1LG_1RB0LC_0LE0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RE0RD_1RB1RG_1LB0RC_0RE0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10031_07 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0LD_1LB1LG_1RB0LC_0LF0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RE0RD_1RB1RG_1LB0RC_0RF0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10031_08 : ~halts (TM_from_str "1RB1LF_1LC1RB_---0RD_0LF1RE_1LA1RB_1LG0LC_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_---0LD_0RF1LE_1RA1LB_1RG0RC_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10031_09 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LA1LD_1RE0LC_1RF1RA_0RB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RA1RD_1LE0RC_1LF1LA_0LB0LG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10031_10 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LA1RD_0RE0LC_1LC0RC_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RA1LD_0LE0RC_1RC0LC_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10031_11 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LD0RD_1RE0RB_1LA0RF_0LE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RD0LD_1LE0LB_1RA0LF_0RE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10031_12 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LD0RD_1RE0RB_1LA1RB_0LE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RD0LD_1LE0LB_1RA1LB_0RE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10031_13 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LE1RD_0RF0RB_---1LF_0LG0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RE1LD_0LF0LB_---1RF_0RG0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10031_14 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LE1RD_1LA0RB_---1LF_0LG0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_0RE1LD_1RA0LB_---1RF_0RG0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
