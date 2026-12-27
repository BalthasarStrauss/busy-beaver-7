(* BEC7_1849.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1849) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1849_00 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_1LE1RD_0RF0LE_0LD1RG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_1RE1LD_0LF0RE_0RD1LG_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1849_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_0RE1RD_1LB1RF_1RA1RG_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_0LE1LD_1RB1LF_1LA1LG_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1849_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0RC_1LE0RC_0RG0LF_0LE1RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LD0LC_1RE0LC_0LG0RF_0RE1LA_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1849_03 : ~halts (TM_from_str "1RB---_1LC0RG_0LC1RD_0LE1LD_1RF0LF_1RE1RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RC1LD_0RE1RD_1LF0RF_1LE1LG_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1849_04 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_0LE0RB_1RF0LD_0RF1RG_1LC1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1849_05 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LC0LC_0RF0RE_0RG1RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RC0RC_0LF0LE_0LG1LC_1RA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1849_06 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LE_1RF1LE_1LE0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RE_1LF1RE_1RE0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1849_07 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_0RF1RF_1RA1RG_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_0LF1LF_1LA1LG_1RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1849_08 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0RG0RF_1RA0RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0LG0LF_1LA0LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1849_09 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1LB0RF_1RA0RG_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1RB0LF_1LA0LG_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1849_10 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1RG0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1LG0LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1849_11 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1RF_1RG1RF_0RG0LB_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1LF_1LG1LF_0LG0RB_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1849_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0RG0RF_1RB0RA_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0LG0LF_1LB0LA_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1849_13 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0RB_0RG0RF_0LE1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0LB_0LG0LF_0RE1LA_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1849_14 : ~halts (TM_from_str "1RB---_1LC1RD_0RC1RB_1LE1RF_1LA1LE_1RC0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1849_15 : ~halts (TM_from_str "1RB---_1LC1RF_1LB1LD_1RE0LD_0RE1RF_1LG0RF_0LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1849_16 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC0RD_0RB0LF_0LE1LC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC0LD_0LB0RF_0RE1RC_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1849_17 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RE_1LF0LE_0RG0LF_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LE_1RF0RE_0LG0RF_1RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1849_18 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RG_1LF1LA_0RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LG_1RF1RA_0LE0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1849_19 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RC_1LE1RD_1RD0LF_1LA1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1849_20 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RE0LD_0RF0LD_1LG1RA_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_1LE0RD_0LF0RD_1RG1LA_0RG1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1849_21 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RG_1LA0LE_0LF0LE_1RF0RB_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LG_1RA0RE_0RF0RE_1LF0LB_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1849_22 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LF0LE_0LD1LC_0LA1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1RF0RE_0RD1RC_0RA1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1849_23 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0LA_1LB0LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1849_24 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1LA_1RD0LG_1LF0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
