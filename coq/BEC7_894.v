(* BEC7_894.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 894) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_894_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0RG_1RA1RF_0RA---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0LG_1LA1LF_0LA---_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_894_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0LF_1RD0RF_0RG0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0RF_1LD0LF_0LG0RC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_894_02 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RG_1LA1RD_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LG_1RA1LD_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_894_03 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_894_04 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1RC1RD_1RG0LF_0LE1LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1LC1LD_1LG0RF_0RE1RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_894_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1LD_1LA0LG_0RE0RA_---1RC_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_894_06 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LC_1LE1LG_1RA0LD_0RA1RE_1LE1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_894_07 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA1RC_1RC1RE_1RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RA1LC_1LC1LE_1LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_894_08 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RC_0LE0LD_1RA1LE_0RC1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LC_0RE0RD_1LA1RE_0LC1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_894_09 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1RC_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1LC_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_894_10 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD1RC_1LE0LD_0RF0RB_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD1LC_1RE0RD_0LF0LB_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_894_11 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RE1RD_1LB1RD_1RA1RC_0RG---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LE1LD_1RB1LD_1LA1LC_0LG---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_894_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RE0LD_0LC0LG_0RB1RA_0LC---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LE0RD_0RC0RG_0LB1LA_0RC---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_894_13 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RD0LC_0LB1RE_0RA---_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LD0RC_0RB1LE_0LA---_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_894_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LC0LD_1RE1RB_0LB---_0RG1RF_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RC0RD_1LE1LB_0RB---_0LG1LF_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_894_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB1LG_0LC0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB1RG_0RC0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_894_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LE1RB_1LB---_0RA0RG_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RE1LB_1RB---_0LA0LG_1RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_894_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LB_0RE0RF_---1RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RB_0LE0LF_---1LG_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_894_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_0LB1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_0RB1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_894_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_1RD1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1LD1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_894_20 : ~halts (TM_from_str "1RB0RF_1LC1RD_0RB0LC_1LE1RA_1LC1RF_1RE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LD_0LB0RC_1RE1LA_1RC1LF_1LE1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_894_21 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1RF0RA_0LG1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1LF0LA_0RG1LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_894_22 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE1LF_1RF1LG_0LC0RA_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_894_23 : ~halts (TM_from_str "1RB0RF_1RC0RD_0RD0RB_1RE0LB_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_0LD0LB_1LE0RB_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_894_24 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD---_0LE0LD_1RA0RF_1LD1RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD---_0RE0RD_1LA0LF_1RD1LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
