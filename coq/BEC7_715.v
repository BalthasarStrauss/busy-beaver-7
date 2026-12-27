(* BEC7_715.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 715) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_715_00 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RA1RD_1RF1LE_0LD0LE_0RG---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LA1LD_1LF1RE_0RD0RE_0LG---_1RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_715_01 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD1RC_0RB0LD_1LA0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD1LC_0LB0RD_1RA0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_715_02 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF0LD_1LE0LA_0RA0LE_1RD0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LF0RD_1RE0RA_0LA0RE_1LD0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_715_03 : ~halts (TM_from_str "1RB1RC_1RC1RD_0RD---_1LE0RB_1LF1RE_1LG0LF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LD_0LD---_1RE0LB_1RF1LE_1RG0RF_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_04 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1LE0RF_1RG1RF_---1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1RE0LF_1LG1LF_---1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_05 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1RE0RG_1RF1RE_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1LE0LG_1LF1LE_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_06 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA0LG_1RE0RE_0RF1RE_1LB0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA0RG_1LE0LE_0LF1LE_1RB0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_715_07 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0RD_1RE0RA_1LF1RC_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_0RF0LD_1LE0LA_1RF1LC_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_715_08 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LA1RF_1LE0RD_0LE0LA_1RG1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LD_1RA1LF_1RE0LD_0RE0RA_1LG1LC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_715_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RD0LC_1LE0RB_1LF1LF_1LB1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0LD0RC_1RE0LB_1RF1RF_1RB1RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_715_10 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RF1RD_1LE0RD_0LE1LA_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_0LF1LD_1RE0LD_0RE1RA_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_11 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_1LE1RD_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD0LA_1RE1LD_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_715_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0LG0LF_1LB1LD_1RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_715_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LE_1LG0LF_1LE1LD_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_715_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LF_1LB1LA_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_15 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LA0RG_1LE0RD_0LE1LF_---0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RB_1RA0LG_1RE0LD_0RE1RF_---0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_715_16 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RB_0LD0LE_1LF0RA_1RG1LE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LB_0RD0RE_1RF0LA_1LG1RE_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_715_17 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD---_0LB0LE_1LF0RA_1LG1RF_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_1LD---_0RB0RE_1RF0LA_1RG1LF_1LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_715_18 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LC0LD_1LE1RB_1RA0RF_---0RB_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RC0RD_1RE1LB_1LA0LF_---0LB_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_715_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1RE_0RF0LE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1LE_0LF0RE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RE1RF_0LD1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LE1LF_0RD1LG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_21 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD1RG_1LA1RD_1LF0RE_0LF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LC_1LD1LG_1RA1LD_1RF0LE_0RF0RA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1001 *)
Lemma bec7_715_22 : ~halts (TM_from_str "1RB1RE_1RC0RF_1RD0RB_1LE1LD_1RF0LD_0LG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1LD0LB_1RE1RD_1LF0RD_0RG0LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_715_23 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0LA_1LB0RC_0LB1LF_0LB0LG_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_715_24 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_0LA---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_0RA---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
