(* BEC7_1308.v — 19 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1308) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1308_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0LD1RA_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0RD1LA_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1308_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LC1LD_1RD1LE_---1RA_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0RC1RD_1LD1RE_---1LA_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1308_02 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RD0LC_0LB1LE_1RA0RG_1LE---_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0LD0RC_0RB1RE_1LA0LG_1RE---_1LF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1308_03 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RC_0LD0LE_1RA1LE_0RG0RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LC_0RD0RE_1LA1RE_0LG0LB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1308_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RD_---1RE_0RF1LB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LD_---1LE_0LF1RB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1308_05 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD1RF_1LB---_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD1LF_1RB---_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1308_06 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD0RG_0LE---_0LE0LA_1LE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_0LD0LG_0RE---_0RE0RA_1RE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1308_07 : ~halts (TM_from_str "1RB1RF_1RC1RG_0RD1RE_1LB1RD_1LA---_0LF0LB_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_0LD1LE_1RB1LD_1RA---_0RF0RB_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1308_08 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RD_1RE0LD_0RF1RE_1LC1RA_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1308_09 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RD0LB_1LE1RD_0RA0LE_0RD---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LD0RB_1RE1LD_0LA0RE_0LD---_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1308_10 : ~halts (TM_from_str "1RB1RG_0RC---_0RD1RC_1LE1RA_1LF0RF_1RC0LF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD1LC_1RE1LA_1RF0LF_1LC0RF_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1308_11 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RF_1LE1RD_0RC0LE_0RG0LC_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LF_1RE1LD_0LC0RE_0LG0RC_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1308_12 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RD_0RE1RD_1LF0RA_1LB1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LD_0LE1LD_1RF0LA_1RB1RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1308_13 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RD_0RE0RG_---1LF_1LB1RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LD_0LE0LG_---1RF_1RB1LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1308_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_0LE1LB_1RA0LD_0RA---_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_0RE1RB_1LA0RD_0LA---_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1308_15 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LD1RC_1RA1RE_1LF0RE_0LF0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LC_1RD1LC_1LA1LE_1RF0LE_0RF0RD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1308_16 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RC_0LE1LE_1LG1RF_0LA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1308_17 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RB_0RE0LD_1LF1RA_1LD1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LB_0LE0RD_1RF1LA_1RD1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1308_18 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RC_1LG0LE_1RF1LE_---1RG_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
