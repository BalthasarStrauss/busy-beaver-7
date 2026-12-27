(* BEC7_1902.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1902) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0LB0LG_1RA1LE_---1RB_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=011 *)
Lemma bec7_1902_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_1LE---_0LC0RB_1RE0LB_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_1RE---_0RC0LB_1LE0RB_1RA0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat A D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1902_02 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LG_1RA1LE_0LC0LF_0LE0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1902_03 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LG0LE_0RC1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_04 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LF_0LF1LE_---0LD_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1902_05 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_0LA1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_0RA1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1902_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_0RE0LD_1LC1RF_---0RB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_0LE0RD_1RC1LF_---0LB_0LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1902_07 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA1RG_1LE0RD_0LE1LF_1RF1RB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA1LG_1RE0LD_0RE1RF_1LF1LB_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1902_08 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_1LF1LC_1RB---_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1902_09 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0RA_1LE1RD_0LF0LE_0RA0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0LA_1RE1LD_0RF0RE_0LA0RD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1902_10 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1LD1RF_0RG0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1RD1LF_0LG0LE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1902_11 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LF_1RG0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RF_1LG0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1902_12 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD0RA_0RE1LD_1RF0LC_1RC0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD0LA_0LE1RD_1LF0RC_1LC0LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1902_13 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_0RF1LE_0LE0LC_---0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LG_0LF1RE_0RE0RC_---0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1902_14 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RG_0RF1LE_0LE0LC_---1RB_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LG_0LF1RE_0RE0RC_---1LB_0LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1902_15 : ~halts (TM_from_str "1RB0RC_0LC1RE_0RA1LD_0LC1LA_1RA0LF_1LE1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_16 : ~halts (TM_from_str "1RB0RC_0RC1RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1902_17 : ~halts (TM_from_str "1RB0RC_1LC1RB_0LD0LC_0RE0LB_1LD1RF_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LB_0RD0RC_0LE0RB_1RD1LF_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1902_18 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_0RE0LD_1LF1LG_1LG0RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_0LE0RD_1RF1RG_1RG0LG_0RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_19 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RC0RD_1RE1RD_1LF0RE_0LF0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1LC0LD_1LE1LD_1RF0LE_0RF0RB_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_20 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD1RG_1LE1RD_1LA0LE_0LA---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD1LG_1RE1LD_1RA0RE_0RA---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_21 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LC1LD_1RE0RG_---1RF_0RA1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RC1RD_1LE0LG_---1LF_0LA1RA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1902_22 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD0LC_0LE---_0RF1LE_1RA1RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LD0RC_0RE---_0LF1RE_1LA1LG_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_23 : ~halts (TM_from_str "1RB0RD_1LC1RF_---0RD_1LE1RD_1LA0LE_0RG1RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_---0LD_1RE1LD_1RA0RE_0LG1LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1902_24 : ~halts (TM_from_str "1RB0RD_1RC0RD_0RD0RF_1LE1RD_0LA0LE_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_0LD0LF_1RE1LD_0RA0RE_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
