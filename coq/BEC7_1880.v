(* BEC7_1880.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1880) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1880_00 : ~halts (TM_from_str "1RB0RE_0LC0RB_0RA1LD_1RA1LF_0LF---_1RG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1880_01 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1LG0RF_---1RE_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1RG0LF_---1LE_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1880_02 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RC0RF_0RG1LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_0LG1RF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1880_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_0LB1RE_0RF1RF_1RA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_0RB1LE_0LF1LF_1LA1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1880_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_0RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_0LG1LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1880_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF1RF_1RG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF1LF_1LG0LA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1880_06 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD1RG_1LA0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD1LG_1RA0RB_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=11 *)
Lemma bec7_1880_07 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RD1RB_1RB0LF_1LG0LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1880_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD1RC_1LA0LD_0RA0LF_1LG1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD1LC_1RA0RD_0LA0RF_1RG1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1880_09 : ~halts (TM_from_str "1RB0RE_1RC0RC_1RD1RG_1LA0RG_1LF1RE_0LA0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_1LD1LG_1RA0LG_1RF1LE_0RA0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1880_10 : ~halts (TM_from_str "1RB0RE_1RC0RD_1RD---_0LE0RB_0LF1LF_1LG1LD_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1880_11 : ~halts (TM_from_str "1RB0RE_1RC0RE_0RD1RD_1LB0RG_1LF0RE_0LF0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_0LD1LD_1RB0LG_1RF0LE_0RF0RA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1880_12 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD0RG_1LB---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1LD0LG_1RB---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1880_13 : ~halts (TM_from_str "1RB0RF_0LC---_1LD0RB_1LE1LG_1RA0LD_0RA1RE_1LE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1880_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD1RC_1LE1RG_1LF1LA_1RC0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0LD1LC_1RE1LG_1RF1RA_1LC0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1880_15 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LC0LD_1LE1LF_1RB1LD_---1RG_0LC1LA") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1880_16 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LB_1RB0LE_1RG1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RB_1LB0RE_1LG1RB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1880_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LC0LD_1RG1RA_1RE1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RC0RD_1LG1LA_1LE1RF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1880_18 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LD_1RA0RG_0RC---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RD_1LA0LG_0LC---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1880_19 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE1LA_0RB0RC_0LC0LA_1LA1LG_0LF---") c0.
Proof. solve_bec7_vm 1000%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1880_20 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RE0LD_0LB1RA_0RA0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LE0RD_0RB1LA_0LA0LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1880_21 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RE0LD_0LB1RA_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LE0RD_0RB1LA_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1880_22 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD1RC_1LE0LD_0RF0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1880_23 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LE1LD_0LB---_1RF1LC_0RA0LG_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C A F [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1880_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB1LG_1LC0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB1RG_1RC0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
