(* BEC7_1244.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1244) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1244_00 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD0RE_0LA---_0RF1RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RB_1LD0LE_0RA---_0LF1LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1244_01 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RG0RA_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LG0LA_0RD1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1244_02 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_0RE0LD_0LA1LC_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_0LE0RD_0RA1RC_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1244_03 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RG_1RE0RF_0LE1LA_1LE0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LG_1LE0LF_0RE1RA_1RE0LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1244_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1LA_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1RA_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1244_05 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1LC---_0LE1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1RC---_0RE1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1244_06 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1LC---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1RC---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1244_07 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RE0RD_1LA1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1LC_1LE0LD_1RA1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1244_08 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RA0LD_1RD1RB_0RF0LF_1LG0RF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1244_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1RC_1LE0LD_0RA0LD_0RG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1LC_1RE0RD_0LA0RD_0LG---_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1244_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1LG_1RA---_1RG1RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1RG_1LA---_1LG1LA_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1244_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LC_0RE1RG_1LB1RA_1RD0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD0RC_0LE1LG_1RB1LA_1LD0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1244_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA1RD_1RC0LB_1RC1LB_0LE0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1244_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LG0LD_1LE0LC_1LF1LD_0RB0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RG0RD_1RE0RC_1RF1RD_0LB0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1244_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1RE0LC_1LF0RE_1LG0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1LE0RC_1RF0LE_1RG0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1244_15 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RD1RE_0RA0RG_1LE---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LD1LE_0LA0LG_1RE---_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1244_16 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_0RG0RA_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_0LG0LA_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1244_17 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LC_0LE1RE_0RF0LD_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0LD0RC_0RE1LE_0LF0RD_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1244_18 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0RG_0RE---_0LE0LA_1LE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_0LD0LG_0LE---_0RE0RA_1RE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1244_19 : ~halts (TM_from_str "1RB1RG_0LC---_0RD0LC_1LE0RA_1LF1RE_0RA0LF_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LD0RC_1RE0LA_1RF1LE_0LA0RF_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1244_20 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD0LB_0RE1RA_1LC0RF_1RE1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD0RB_0LE1LA_1RC0LF_1LE1LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=11 *)
Lemma bec7_1244_21 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RD1RC_1LE0RA_1LF1RB_0RB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LC_0LD1LC_1RE0LA_1RF1LB_0LB0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1244_22 : ~halts (TM_from_str "1RB1RG_0LC1RF_---0LD_1LE1LD_1RB1LG_0RA0RF_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1244_23 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD---_0RE0LD_1LF1RB_1LD1RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0RD---_0LE0RD_1RF1LB_1RD1LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1244_24 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LC0LD_0RE1LA_1RF---_1LD1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_0RC0RD_0LE1RA_1LF---_1RD1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
