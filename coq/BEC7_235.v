(* BEC7_235.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 235) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_235_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1LD_0LF1RG_0RB1RF_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1RD_0RF1LG_0LB1LF_1RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_235_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LG_1RG1RF_0RC0RA_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RG_1LG1LF_0LC0LA_0LF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_235_02 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RC_1LE0LG_0LF1RF_1LA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_235_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LA1LD_1RE0LG_0RE0RC_0LG1LF_0LD1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_235_04 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_0LE0RB_1LF---_0RG0LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_0RE0LB_1RF---_0LG0RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_235_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LF0LE_0LD1LC_0LA1LG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1RF0RE_0RD1RC_0RA1RG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_235_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1RA0RG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1LA0LG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_235_07 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_1LE0LF_0LF1LE_0RB0LE_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_1RE0RF_0RF1RE_0LB0RE_0LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_235_08 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_235_09 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1RE_1LF0LE_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_235_10 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LA_0LB0RD_1LG1LF_0LG1LA_0RC0LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_235_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LG_0LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_235_12 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RC_1LA1LE_0LF1LE_1RB0RG_0LG1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_235_13 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1RD_0RA1LC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1LD_0LA1RC_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=01 d1=01 *)
Lemma bec7_235_14 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1RC_1RF0RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1LC_1LF0LG_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_235_15 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RF1RB_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LF1LB_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_235_16 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RG1LA_1LD0RE_1RB1RF_1RE1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_0LG1RA_1RD0LE_1LB1LF_1LE1LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_235_17 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RE_1LA1RD_---1RF_0RG1LB_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LE_1RA1LD_---1LF_0LG1RB_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_235_18 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RE_0LE---_0LA1LA_1RG0RF_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LE_0RE---_0RA1RA_1LG0LF_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_235_19 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RB_0LE---_1RD1LA_0RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LB_0RE---_1LD1RA_0LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_235_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_0RE1RF_1LA1LE_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_0LE1LF_1RA1RE_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_235_21 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA---_1RB0RF_1RG0RG_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA---_1LB0LF_1LG0LG_1RE1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_235_22 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LA0RD_0RE1RD_1LC1RF_1RG0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_1RA0LD_0LE1LD_1RC1LF_1LG0LC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_235_23 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF1RD_0LC0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF1LD_0RC0LG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_235_24 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF1RD_0LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF1LD_0RC1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.
