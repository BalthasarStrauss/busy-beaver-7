(* BEC7_1294.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1294) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0RD_1LB1RD_1RF1RA_1LG0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0LD_1RB1LD_1LF1LA_1RG0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1294_01 : ~halts (TM_from_str "1RB---_0LC1RB_1LA1LD_0LB1LE_1RF0LE_0RF0RG_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat E F G [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_02 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1RC_1RA0RE_1LF1RE_0LD0LF_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1RD1LC_1LA0LE_1RF1LE_0RD0RF_1RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1294_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LE_0RE1RG_1LA1RC_0LB1LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RE_0LE1LG_1RA1LC_0RB1RF_0LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=01 *)
Lemma bec7_1294_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1LE1LG_0RF1LD_1LB1LA_0LF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RC_0LE0RD_1LE1LA_1RG0LF_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_06 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RC_0LD1RE_0LF0RG_1LA1LE_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LC_0RD1LE_0RF0LG_1RA1RE_0LC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1294_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_0LF0LE_0RG1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_0RF0RE_0LG1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1294_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1LB0LE_0LB1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1RB0RE_0RB1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1294_09 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0RF_1LE1RC_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1LD0LF_1RE1LC_1RF0RE_0LG0RE_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1294_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG1RD_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG1LD_1RF0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1294_11 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LB_0LE0LC_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1294_12 : ~halts (TM_from_str "1RB---_1LC0LB_0RF1RD_---1RE_1LB1RE_0RG1RC_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_0LF1LD_---1LE_1RB1LE_0LG1LC_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_13 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0LD_1RE1LD_0LF0RB_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1294_14 : ~halts (TM_from_str "1RB---_1LC0LD_0LE1LD_0LB0RE_1RF0LG_0RF0RA_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_15 : ~halts (TM_from_str "1RB---_1LC0LD_0LF0RB_1RE1LD_0RB0RE_0RG1LF_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1294_16 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB---_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1294_17 : ~halts (TM_from_str "1RB---_1LC0RA_0LC1LD_1LE0RG_0RE1RF_0LB0RD_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RC1RD_1RE0LG_0LE1LF_0RB0LD_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_18 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1LA0RD_0LF0LG_1LF1RE_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1294_19 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1294_20 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF0RG_1LD1RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF0LG_1RD1LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_21 : ~halts (TM_from_str "1RB---_1LC1RB_1RF0RD_1LE1RD_0LC0LE_0RB0RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LF0LD_1RE1LD_0RC0RE_0LB0LG_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1294_22 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LC_1LA0RD_0LF1LD_1RB1LG_0LF0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1294_23 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RC_0LD1LE_0RC1RF_1RE0LG_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LC_0RD1RE_0LC1LF_1LE0RG_1LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1294_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LE0LD_1RF1LE_1LG0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0RE0RD_1LF1RE_1RG0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
