(* BEC7_1246.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1246) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1246_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1RD_0RE0LC_1RF1RA_0RG0RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1RD1LD_0LE0RC_1LF1LA_0LG0LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_01 : ~halts (TM_from_str "1RB---_0LC0LE_1RF0LD_1LE1LC_1LA1LB_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_1LA0LF_1RB1LF_1RG0LE_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1246_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LA1LD_1LE1RG_1RB0LE_0RG0RC_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RA1RD_1RE1LG_1LB0RE_0LG0LC_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1246_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1RD_1RC0LD_0LF0RE_1LB1LD_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1LD_1LC0RD_0RF0LE_1RB1RD_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1246_05 : ~halts (TM_from_str "1RB---_0LC1RG_1LF1LD_0LE0LB_0LC0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1246_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RA_0LE0LF_1RA1LD_0LG1LF_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_07 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RC_0LE0LD_1RG0LF_1RE1LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LC_0RE0RD_1LG0RF_1LE1RE_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1246_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RB_0LE1LG_0LE0LF_1RF1RC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LB_0RE1RG_0RE0RF_1LF1LC_1RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1246_09 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RB_1LE0LG_1LF0RC_1RC0LE_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1246_10 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0LA_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1246_11 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1RC_1LE0RB_0LF1LF_1RA0LG_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_12 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1LD_0RB0LB_1LA1LB_1RG1LF_0LC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1246_13 : ~halts (TM_from_str "1RB---_1LC0LG_0LE1RD_0LB1LD_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_14 : ~halts (TM_from_str "1RB---_1LC0RA_0RG1RD_0RB1LE_1LF1RE_0LC0LF_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LG1LD_0LB1RE_1RF1LE_0RC0RF_1LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LF_0RG1RD_0RF1LA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RF_0LG1LD_0LF1RA_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1246_16 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RB0LD_1RE1RF_0LB0RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LB0RD_1LE1LF_0RB0LG_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_17 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1LF1RG_0RE1RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1RF1LG_0LE1LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1246_18 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RF_1LC1RG_0LE0RG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LF_1RC1LG_0RE0LG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1246_19 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1LE0RG_0RF0RG_1RA1RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1RE0LG_0LF0LG_1LA1LE_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1246_20 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_1LB1LA_1RB0RF_0RC0RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_1RB1RA_1LB0LF_0LC0LG_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1246_21 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_0LE0LE_1LC0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1246_22 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_1RC0LE_1LC0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1246_23 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1LE1RD_1RF0LE_0LG1RF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1RE1LD_1LF0RE_0RG1LF_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1246_24 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LC_0LE0RD_0RB1LF_1LB0LG_0LF1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
