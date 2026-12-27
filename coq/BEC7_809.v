(* BEC7_809.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 809) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_809_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LB0LF_0LG0RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_809_01 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_0LB0LF_1RA1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_809_02 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_809_03 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA0RC_1LE0LD_1LB0LF_1LG1LD_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_809_04 : ~halts (TM_from_str "1RB1RE_0RC0RB_0LD1LF_1LA0LC_1LC1RF_0RE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_0RD1RF_1RA0RC_1RC1LF_0LE1RG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_809_05 : ~halts (TM_from_str "1RB1RE_0RC1LB_1RD0LB_0RE---_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RB_1LD0RB_0LE---_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_809_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1LD_---0RF_1LF1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1RD_---0LF_1RF1LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_809_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA1LG_0RF0RD_0LC0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA1RG_0LF0LD_0RC0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_809_08 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RG1RD_---1RE_1LF0RE_0LF1LA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_0LG1LD_---1LE_1RF0LE_0RF1RA_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_809_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC1LA_0RF1RB_1LC0RE_1RG1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC1RA_0LF1LB_1RC0LE_1LG1LB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=2 qL=- d1=10 *)
Lemma bec7_809_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RF1LD_1LE0RF_1RA0LD_1RA0LB_1RC---") c0.
Proof. solve_becpos7_vm 1000%N 2%nat E A (@nil Sym) (@nil Sym) [1;1] [1;0] [1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_809_11 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RD_1LF0RE_0LF1LG_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LD_1RF0LE_0RF1RG_0LG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_809_12 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD1RF_0LD0LA_1LD0RE_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD1LF_0RD0RA_1RD0LE_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_809_13 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1RG_1LA1RD_1LF0RE_0LF0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1LG_1RA1LD_1RF0LE_0RF0RA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_809_14 : ~halts (TM_from_str "1RB1RE_1RC0RD_1RD1RG_1LA1RD_1LF0RE_0LF0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LD_1LD1LG_1RA1LD_1RF0LE_0RF0RA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_809_15 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF---_1LB0LG_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_809_16 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_0LE0LD_0RB1LC_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_0RE0RD_0LB1RC_1LA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_809_17 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RC_0LE0LD_1RA1LE_0LF0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LC_0RE0RD_1LA1RE_0RF0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_809_18 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LD1LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_809_19 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD0LE_1RD1LC_1RA0LC_1RG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RF_1RD0RE_1LD1RC_1LA0RC_1LG0LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_809_20 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD---_1LE1RC_1LA0LE_0RD1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD---_1RE1LC_1RA0RE_0LD1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_809_21 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RA0LD_0LC1LE_1LC0RG_---1RC_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1LC_1LA0RD_0RC1RE_1RC0LG_---1LC_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_809_22 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_0RB1RA_0RB---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_0LB1LA_0LB---_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_809_23 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1LE0RC_0RA1RG_0RA0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1RE0LC_0LA1LG_0LA0LE_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_809_24 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RF_1LE---_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LF_1RE---_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
