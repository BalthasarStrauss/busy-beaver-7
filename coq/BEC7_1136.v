(* BEC7_1136.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1136) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1136_00 : ~halts (TM_from_str "1RB0RC_0LC0RB_0RD1RC_1LE1RD_0LF0LE_1RG1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LB_0LD1LC_1RE1LD_0RF0RE_1LG1RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1136_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LC0LD_1RE1LD_0RF1RA_1RB1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LG_0RC0RD_1LE1RD_0LF1LA_1LB1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1136_02 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD0RA_0LE1LB_1LF1RG_1RC1LE_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=010 *)
Lemma bec7_1136_03 : ~halts (TM_from_str "1RB0RD_0LC0RA_---1LD_1RE0LF_1RA1RD_0RC0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_---1RD_1LE0RF_1LA1LD_0LC0RG_0RD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1;0] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1136_04 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RF_1LE0RE_1RB0LE_---1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LF_1RE0LE_1LB0RE_---1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1136_05 : ~halts (TM_from_str "1RB0RD_0RC1RB_1RD1RF_1LE1RD_1LA0LE_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1LD1LF_1RE1LD_1RA0RE_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1136_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LC_0LE1RD_1RE0RF_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA1RC_0RE1LD_1LE0LF_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1136_07 : ~halts (TM_from_str "1RB0RD_1LC0LD_1LA0LB_0LC1RE_0RF1RC_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_1RA0RB_0RC1LE_0LF1LC_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1136_08 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RB---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1136_09 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE1LF_0LD---_1LG1RG_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1136_10 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF1LE_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1136_11 : ~halts (TM_from_str "1RB0RE_0LC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1136_12 : ~halts (TM_from_str "1RB0RE_0RC0LB_0LD1RE_1LB1RD_0RF1RF_1RD1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_0RD1LE_1RB1LD_0LF1LF_1LD1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1136_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_1LE---_0LF1LE_1LA0LC_0RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1136_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LA0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RA0LG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1136_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_0LF---_0RG0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_0RF---_0LG0RA_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1136_16 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RA1RD_1LE0LF_0LA1LA_0RB0LG_1LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1136_17 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB1RD_1RD0RA_---1RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB1LD_1LD0LA_---1LG_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1136_18 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE1RF_1LA0LE_1RD0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE1LF_1RA0RE_1LD0RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_1136_19 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LE_1LB1LC_1RA0LC_1RG1RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RE_1RB1RC_1LA0RC_1LG1LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;0] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1136_20 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LB_1RB0LE_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RB_1LB0RE_1RC0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1136_21 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_0RE1LA_---1RC_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RD1LC_0LE1RA_---1LC_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1136_22 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LC0LD_1LE1LF_1RF1LD_---0RB_0LC1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1136_23 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LD1LB_1RE0LD_0RE0RA_0LA1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_1136_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LD_1RB0RE_0LC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RD_1LB0LE_0RC1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.
