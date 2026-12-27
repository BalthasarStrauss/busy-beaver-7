(* BEC7_198.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 198) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_198_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RA1RF_1RG1RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LA1LF_1LG1LC_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_198_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF---_1LD0RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF---_1RD0LG_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_198_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_---0RF_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_---0LF_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_198_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RF0RE_1RG0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LF0LE_1LG0RB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_198_04 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD1RC_1LE0RC_1RA0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LD1LC_1RE0LC_1LA0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_198_05 : ~halts (TM_from_str "1RB1RA_1LC1LE_---1LD_1LA0LD_0RF0RF_0RB1RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_---1RD_1RA0RD_0LF0LF_0LB1LG_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_198_06 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RA1LD_0RE0LD_0LB1RE_1RG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0LA1RD_0LE0RD_0RB1LE_1LG0LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_198_07 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF1LD_0LE---_1LB0LE_1RG0LF_0RG1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_198_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_1RE1LF_---1RA_1LE0LA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_1LE1RF_---1LA_1RE0RA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_198_09 : ~halts (TM_from_str "1RB1RB_1RC0LB_0LD0RC_0RA1LE_1LF1LA_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_198_10 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RA_0LG1RE_1LF0RE_0LF0LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LA_0RG1LE_1RF0LE_0RF0RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_198_11 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0RC_0LD1LE_1RE1RF_0RG1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD0LC_0RD1RE_1LE1LF_0LG1RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_198_12 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE1LA_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE1RA_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_198_13 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LB_1RE0RG_0RF---_1LB0RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RB_1LE0LG_0LF---_1RB0LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_198_14 : ~halts (TM_from_str "1RB1RD_0LC1RD_1RA1LB_0RC0LE_---0LF_1RG1LF_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_198_15 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_0RE0LG_1LF1RE_1LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_0LE0RG_1RF1LE_1RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_198_16 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE1LB_1RF0RE_1RG1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE1RB_1LF0LE_1LG1LE_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_198_17 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC1LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_198_18 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LE1LD_1LE1LG_1LA1LE_1LA0RF_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_198_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RB0LD_0RE0LC_1RA0RF_---1RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_1LB0RD_0LE0RC_1LA0LF_---1LA_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_198_20 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0RD_1LE1RD_1RB1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RA0LD_1RE1LD_1LB1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_198_21 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_1RA1LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_198_22 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD0RD_0LE---_1RA1LF_1RA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_198_23 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RC_1LA0LG_1LF0RE_0LF0RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1LC_1RA0RG_1RF0LE_0RF0LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_198_24 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RF1LD_1RA0LB_0LC0RE_1RE1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
