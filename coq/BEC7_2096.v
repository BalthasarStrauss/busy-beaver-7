(* BEC7_2096.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2096) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2096_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LC0LD_1RE1RB_1RA---_1RE1LD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RC0RD_1LE1LB_1LA---_1LE1RD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2096_01 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LG1LD_1RE1LD_0RF0RE_0LB0LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2096_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LC_0LE0RA_---1LB_1RD0RD_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LD0RC_0RE0LA_---1RB_1LD0LD_1LB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2096_03 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LC_0RD1RE_0RF0RF_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RC_0LD1LE_0LF0LF_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2096_04 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RD_1LE1RD_---1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LD_1RE1LD_---1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2096_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_1LE0LD_0RA0LD_0RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_1RE0RD_0LA0RD_0LG---_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_2096_06 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD1RD_1LF1LE_1RC0LE_0RG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD1LD_1RF1RE_1LC0RE_0LG0LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2096_07 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RB_0LB---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LB_0RB---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2096_08 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1RD_1RE0RG_1LF1RE_0RC0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RE1LD_1LE0LG_1RF1LE_0LC0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_2096_09 : ~halts (TM_from_str "1RB1RG_0LC1LA_0RF1LD_0RE0LD_0LA1RC_1LA---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_0LF1RD_0LE0RD_0RA1LC_1RA---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=01 d1=1 *)
Lemma bec7_2096_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RC_0LE0LD_0RA0LF_1LE0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LC_0RE0RD_0LA0RF_1RE0LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D F [0;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2096_11 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD---_1LE1RD_0RF0LE_0LB1RB_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD---_1RE1LD_0LF0RE_0RB1LB_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2096_12 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_1RF0LE_0RC---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_1LF0RE_0LC---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2096_13 : ~halts (TM_from_str "1RB1RG_1LC---_0RC0RD_1LF1LE_1RC0LE_0LG1LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2096_14 : ~halts (TM_from_str "1RB1RG_1LC---_0RG0LD_1LE1RC_1LF1RE_0RD0LF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0LG0RD_1RE1LC_1RF1LE_0LD0RF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_2096_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RB_1LB1RF_0RD0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LB_1RB1LF_0LD0RD_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2096_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LD_1RF---_1LA1RE_0RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RD_1LF---_1RA1LE_0LF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2096_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2096_18 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RE0LD_0LC0RF_1LB0RD_1RE---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LE0RD_0RC0LF_1RB0LD_1LE---_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_2096_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LC_1LF---_1RA0RG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RC_1RF---_1LA0LG_0LF1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_2096_20 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF0RD_1LE1RD_0LC0LE_1RA1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF0LD_1RE1LD_0RC0RE_1LA1RC_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2096_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RB_0LE1LA_1RD1LF_1LE0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LB_0RE1RA_1LD1RF_1RE0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2096_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RF_1LE1RC_1RD0LF_0RB0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LF_1RE1LC_1LD0RF_0LB0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2096_23 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RC_0LD0LE_1RA1RC_---1RG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LC_0RD0RE_1LA1LC_---1LG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2096_24 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD---_1LE0RD_0LE0LF_1RA1LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD---_1RE0LD_0RE0RF_1LA1RG_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
