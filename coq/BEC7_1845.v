(* BEC7_1845.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1845) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1845_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LF0LF_0RG1LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1845_01 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_1RG1LE_1RC0LE_1RA0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_1LG1RE_1LC0RE_1LA0LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1845_02 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA---_1LE0RD_0LE1LA_0RG1LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA---_1RE0LD_0RE1RA_0LG1RD_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1845_03 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1LC1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1RC1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1845_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RF_0LE0LB_1LF0LD_0RA1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LF_0RE0RB_1RF0RD_0LA1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1845_05 : ~halts (TM_from_str "1RB1RE_0RC1LC_1LD1RA_1LA0LD_0RG1RF_0LF1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RC_1RD1LA_1RA0RD_0LG1LF_0RF1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1845_06 : ~halts (TM_from_str "1RB1RE_1LB1LC_0LD1LD_1RA0LC_---0LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1845_07 : ~halts (TM_from_str "1RB1RE_1LC---_0LF1LD_1LE0RF_1LC0LD_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1845_08 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_0LE0LD_1RF1LF_0RA0RG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_0RE0RD_1LF1RF_0LA0LG_1LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1845_09 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1RC_1LE0LD_0RA0RF_1RG0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RE_1RD1LC_1RE0RD_0LA0LF_1LG0RG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1845_10 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RF0RG_1RB1RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LF0LG_1LB1LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1845_11 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1LD_---0RF_1LG1RF_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1RD_---0LF_1RG1LF_1RF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1845_12 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RB_0RG0RF_0LE---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LB_0LG0LF_0RE---_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1845_13 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LE1LD_1LE1LB_1RF0LC_1LA0RA_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1845_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LG_0RF0RD_0LC0RE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RG_0LF0LD_0RC0LE_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1845_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1LG_---1RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1RG_---1LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1845_16 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RG_---0LA_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1845_17 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RB_1LA---_1LF0RE_0LF0LA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LB_1RA---_1RF0LE_0RF0RA_0RC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1845_18 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_0LA1LF_0LB---_1RG1LD_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1845_19 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0RD_1LE1RD_1LC0LE_0RG1RE_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA0LD_1RE1LD_1RC0RE_0LG1LE_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1845_20 : ~halts (TM_from_str "1RB1RF_0LC0LB_1RD1LC_---1RE_1RF0RA_0RG1RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RB_1LD1RC_---1LE_1LF0LA_0LG1LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1845_21 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RB1LD_1LE0LG_1LF---_1RA0RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LB1RD_1RE0RG_1RF---_1LA0LF_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1845_22 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE1RD_0RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_1LE1LD_0LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1845_23 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LD1RC_0RB0LD_0RF---_1RC1RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_1RD1LC_0LB0RD_0LF---_1LC1LG_1RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1845_24 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD1LE_1RA1RC_0RG1LF_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD1RE_1LA1LC_0LG1RF_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
