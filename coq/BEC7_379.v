(* BEC7_379.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 379) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_379_00 : ~halts (TM_from_str "1RB0RF_1RC1RC_1LD0RE_1LE0LD_1RA0RG_1LB---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LC_1RD0LE_1RE0RD_1LA0LG_1RB---_0LE0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B D (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_01 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RF_1LE1RD_0RC0LE_0LD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LF_1RE1LD_0LC0RE_0RD0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_379_02 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LE1LD_1LC1LB_1RF0LE_0RF0RA_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F A [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_379_03 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RA_1RE0LD_0RF1RE_1LC0RA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LA_1LE0RD_0LF1LE_1RC0LA_0RE0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_379_04 : ~halts (TM_from_str "1RB0RG_0RC0LA_1RD0RE_1LE1RD_0LF0LE_0RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_1LD0LE_1RE1LD_0RF0RE_0LA0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_379_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RF_1LB---_1LD0LE_1RA1LF_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LF_1RB---_1RD0RE_1LA1RF_0LA1RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_379_06 : ~halts (TM_from_str "1RB0RG_0RC1RB_0LD1RD_1RE1RA_1LE1LF_1RB0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_0RD1LD_1LE1LA_1RE1RF_1LB0RF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_379_07 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1LE0RA_1LF0LD_0LB0LF_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1RE0LA_1RF0RD_0RB0RF_0RF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_379_08 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LC0LD_1LE1RC_0RE1RF_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RC0RD_1RE1LC_0LE1LF_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_379_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_1LE1LD_1RB0LD_0RB1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_379_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE1RF_1LC1RB_0RA1LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE1LF_1RC1LB_0LA1RG_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_379_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1LC0LC_1LB1RF_1RA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_1RC0RC_1RB1LF_1LA0LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_379_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF1RD_1RC1LE_1LD0LE_1RA0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF1LD_1LC1RE_1RD0RE_1LA0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_13 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0LF_1RF1RA_0RA---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0RF_1LF1LA_0LA---_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_14 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1RF1RB_0RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1LF1LB_0LA0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_15 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1RB_1RD1LF_1RE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1LB_1LD1RF_1LE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_379_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_0RG1LF_1RA0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_0LG1RF_1LA0LE_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_379_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0RF_1RB1RF_0RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0LF_1LB1LF_0LA0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_18 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1RC_0RB0LD_1RF0RA_0RB0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD1LC_0LB0RD_1LF0LA_0LB0RC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_379_20 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD---_1LE0RD_0LE0LF_1RA1LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD---_1RE0LD_0RE0RF_1LA1RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_379_21 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RA_0LF0LE_1LC0LE_1LA---_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LA_0RF0RE_1RC0RE_1RA---_0RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_22 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RC_0RE0LD_1LC1RF_0LG0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD1LC_0LE0RD_1RC1LF_0RG0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_379_23 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD1LA_1LF0LC_---0LB_1RA0LD_0RA0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_379_24 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1RC_0RE0LD_0LC1RF_0RA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1LC_0LE0RD_0RC1LF_0LA1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
