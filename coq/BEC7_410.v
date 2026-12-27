(* BEC7_410.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 410) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_410_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RE1RF_1LD0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LE1LF_1RD0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_410_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LD_0RB0LF_1RG0RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RD_0LB0RF_1LG0LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_410_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LF_1RG1RF_0RE1LD_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RF_1LG1LF_0LE1RD_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_410_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD0RB_0RA0RF_1RG1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD0LB_0LA0LF_1LG1RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_410_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RA0RD_1LE1RD_0LC0LE_1LF0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LA0LD_1RE1LD_0RC0RE_1RF0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_410_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LB_1RE0LE_0LF1LF_1LA1LE_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_410_06 : ~halts (TM_from_str "1RB---_1RC---_0LD0RF_1LE1LD_1RF0LC_0LB1RG_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 4%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_410_07 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1LD_1LB0RE_1LA1LG_1LD0RD") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_410_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RC1RE_1LF1RE_0LD0LF_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LC1LE_1RF1LE_0RD0RF_0LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_410_09 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RC1LF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LC1RF_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_410_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RF0LE_1LD0LD_1RG1RA_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LF0RE_1RD0RD_1LG1LA_0LG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_410_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0RE0LD_1LC1RF_0RB1RF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0LE0RD_1RC1LF_0LB1LF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_410_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RG_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_410_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD1LE_0RE0LF_1RA1RC_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD1RE_0LE0RF_1LA1LC_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_410_14 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0LE_1LF0LE_1LD1LC_1RG1LD_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_410_15 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LG1RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RG1LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_410_16 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RA0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LA0RG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_410_17 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_0LE---_1RF1LA_1RD1RG_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_0RE---_1LF1RA_1LD1LG_1LF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_410_18 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RF_1LE1RB_0RC0LD_1LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LF_1RE1LB_0LC0RD_1RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_410_19 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_1LF0RE_1RB---_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_1RF0LE_1LB---_1RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_410_20 : ~halts (TM_from_str "1RB0LA_0RC1LE_0RD1RG_1LA1RD_0RC1LF_0LE0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_0LD1LG_1RA1LD_0LC1RF_0RE0LA_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_410_21 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD0RE_1LA0LB_1RF---_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_0RD0LE_1RA0RB_1LF---_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_410_22 : ~halts (TM_from_str "1RB0LA_1LC---_1LG1LD_0RE0LG_1RF1RE_1LG0RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RG1RD_0LE0RG_1LF1LE_1RG0LC_0LF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_410_23 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LF0RD_---0LE_1LA1RE_1LE0RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RF0LD_---0RE_1RA1LE_1RE0LG_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_410_24 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0LB_1RF1RG_1LA1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0RB_1LF1LG_1RA1LF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
