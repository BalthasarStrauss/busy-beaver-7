(* BEC7_1821.v — 19 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1821) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1821_00 : ~halts (TM_from_str "1RB1RG_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1821_01 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LD1LB_0LE1LC_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_02 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_0RE0LD_1LC1RF_0RG0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_0LE0RD_1RC1LF_0LG0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_03 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0LE_1LB1RD_0RF0RG_1RE---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0RE_1RB1LD_0LF0LG_1LE---_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_04 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_0RE---_0LF1LC_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_0LE---_0RF1RC_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_1821_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1RA_1RE0LD_1LF0RE_0LF1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD1LA_1LE0RD_1RF0LE_0RF1RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F B [0;1] [1;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1821_06 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD---_0LD1LA_0RF1LF_0LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD---_0RD1RA_0LF1RF_0RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_07 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_0LF1RF_0RG0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_0RF1LF_0LG0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_08 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_1LC1RF_1LG0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_1RC1LF_1RG0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_09 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RC1RD_0RG0RE_1LF---_1LB1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_0LC1LD_0LG0LE_1RF---_1RB1LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1821_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0LC1LF_0LF1LB_1RA---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0RC1RF_0RF1RB_1LA---_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1821_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0LC1LF_0RF1LB_1RE---_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0RC1RF_0LF1RB_1LE---_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1821_12 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE1LD_0LD1RF_1RE0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE1RD_0RD1LF_1LE0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1821_13 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RE0LD_0LC1RF_1LB0RD_1RE---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RA_0LE0RD_0RC1LF_1RB0LD_1LE---_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_14 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA---_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA---_0RG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1821_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1RD_1LE0RD_0LE0LC_0RB1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1LD_1RE0LD_0RE0RC_0LB1LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_16 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1RD_1LE1RD_0RB0LE_---0RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1LD_1RE1LD_0LB0RE_---0LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1821_17 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_1LE0LD_0RE1RF_1LE0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_1RE0RD_0LE1LF_1RE0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1821_18 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_1LE0LD_0RF0RG_1RA1RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_1RE0RD_0LF0LG_1LA1LE_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
