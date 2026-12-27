(* BEC7_1903.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1903) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1903_00 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_0RC1LE_1RC0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_0LC1RE_1LC0RE_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1903_01 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_0RF1RA_0RD1RE_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RC_0LF1LA_0LD1LE_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1903_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RA_0RA0LG_1RF0LD_1LD1RE_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LA_0LA0RG_1LF0RD_1RD1LE_1RF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G D [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1903_03 : ~halts (TM_from_str "1RB0RE_1LC---_0LE1LD_1LC0LB_1RF0LE_0RF1RG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1903_04 : ~halts (TM_from_str "1RB0RE_1LC0LE_0LE1LD_0LB---_0LF1LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1903_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE0LD_0LC1LG_1RF0LE_1RA1LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE0RD_0RC1RG_1LF0RE_1LA1RE_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1903_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_1RE---_0LF1LE_1LA0LC_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1903_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_1LE1RD_0RF0RB_1RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_1RE1LD_0LF0LB_1LA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1903_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_1LB0LD_0RF0RB_1RG1LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_1RB0RD_0LF0LB_1LG1RF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1903_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_0RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_0LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1903_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RA1RF_1LF1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA1LF_1RF1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1903_11 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1LF---_0RG0LA_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1RF---_0LG0RA_1LD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1903_12 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LC_1LA0RE_1RF0LB_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1LD0RC_1RA0LE_1LF0RB_1LA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1903_13 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LE_1RA1LD_0RF1RE_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RE_1LA1RD_0LF1LE_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1903_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1RB_1RC1RE_1LF0RE_0LF1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1LB_1LC1LE_1RF0LE_0RF1RG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1903_15 : ~halts (TM_from_str "1RB0RE_1RC0RD_0RD---_1RE0RD_1LF1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LD_0LD---_1LE0LD_1RF1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1903_16 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0RG_1RE1RC_1LA---_1LB0RF_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD0LG_1LE1LC_1RA---_1RB0LF_1LD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1903_17 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD0LC_1LE1RA_1LC1RE_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_0LD0RC_1RE1LA_1RC1LE_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1903_18 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RE0RD_1LB1RD_1RA1RG_1LC1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RB_1LE0LD_1RB1LD_1LA1LG_1RC1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1903_19 : ~halts (TM_from_str "1RB0RF_0LC0RD_1RD0LB_1LE1RD_0RA0LE_1RG---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1LD0RB_1RE1LD_0LA0RE_1LG---_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1903_20 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD---_1LE0LG_1RA1LD_1RE0RA_0RA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1903_21 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RC_0LE0LD_1RA1LE_0RC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LC_0RE0RD_1LA1RE_0LC1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1903_22 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LB1RE_0LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RB1LE_0RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1903_23 : ~halts (TM_from_str "1RB0RF_1LC0LD_1LE1LA_0LB1LB_1RF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1903_24 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LC0LD_1RE1RB_1RD---_0RB1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0RC0RD_1LE1LB_1LD---_0LB1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
