(* BEC7_917.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 917) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_917_00 : ~halts (TM_from_str "1RB0RF_1RC0RD_1RD0LB_0RE---_1RF0LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_1LD0RB_0LE---_1LF0RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_917_01 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_0LD0LE_1RG0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_0RD0RE_1LG0RD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_917_02 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RB_0RA0LE_0LD1LC_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD0LB_0LA0RE_0RD1RC_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_917_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RF_0RA1LE_0LD0LE_1LC0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LF_0LA1RE_0RD0RE_1RC0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_917_04 : ~halts (TM_from_str "1RB0RG_0LC0LE_1LE1RD_1RC---_1LF0LB_1RA1RA_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_1RE1LD_1LC---_1RF0RB_1LA1LA_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_917_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0RG_1LE1RD_0RF0LE_0LD1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0LG_1RE1LD_0LF0RE_0RD1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_917_06 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0RC_0LD0LE_1RF1RC_1RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0LC_0RD0RE_1LF1LC_1LA---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_917_07 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RF_1LE0RA_1RB0LE_1LG---_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD1LF_1RE0LA_1LB0RE_1RG---_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_917_08 : ~halts (TM_from_str "1RB0RG_1LC0LA_1LD1RC_1LE0LD_0RF0LD_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_917_09 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LC0LD_1LE0LD_0RE1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RC0RD_1RE0RD_0LE1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_917_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_917_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1LE0RE_1LF1LC_1RA---_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1RE0LE_1RF1RC_1LA---_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_917_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE---_1LF0RA_1RB0LC_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE---_1RF0LA_1LB0RC_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_917_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RB0LD_0RE0LD_1LF---_1LC0RA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1LB0RD_0LE0RD_1RF---_1RC0LA_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_917_14 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_1LC---_---0RA_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_1RC---_---0LA_0RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_917_15 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_1LC1RB_---0RA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_1RC1LB_---0LA_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_917_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LD_1LD1RF_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RD_1RD1LF_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_917_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RF_0LD1RE_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LF_0RD1LE_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_917_18 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1LE0LF_0LF1RD_1RA0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_1RE0RF_0RF1LD_1LA0RA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_917_19 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RA_1RE1RD_1LB0RD_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LA_1LE1LD_1RB0LD_0RB1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_917_20 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RF_0LE0LA_0RG1LF_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD1LF_0RE0RA_0LG1RF_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_917_21 : ~halts (TM_from_str "1RB0RG_1RC1LA_1LD1RC_0RE0LD_1LF1RF_1LD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RA_1RD1LC_0LE0RD_1RF1LF_1RD0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_917_22 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD0LF_1RF0LE_0RF1LB_1RA1LC_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_917_23 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RG_---1LE_0LF0LE_0RA1LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LG_---1RE_0RF0RE_0LA1RE_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_917_24 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE---_1LF0RE_0LF1RB_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE---_1RF0LE_0RF1LB_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
