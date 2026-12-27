(* BEC7_735.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 735) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_735_00 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LD0LC_1RE1LC_0RF0RG_1RA0RE_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_735_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LE_0RF0RG_1RD1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RE_0LF0LG_1LD1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_735_02 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RG_0RF1RG_1RA0RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LG_0LF1LG_1LA0LE_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_735_03 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RG_1LE0RF_---1RD_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LG_1RE0LF_---1LD_1LE0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_735_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA1RG_0LF---_1RD0RF_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA1LG_0RF---_1LD0LF_1RF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_735_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RC1LD_0RE0LD_0LB1RA_1RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LC1RD_0LE0RD_0RB1LA_1LG0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_735_06 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD0RD_1LA1RD_1LF0RE_0LF1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD0LD_1RA1LD_1RF0LE_0RF1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_735_07 : ~halts (TM_from_str "1RB1RE_1RC1RE_0LC0RD_1LA1RG_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_0RC0LD_1RA1LG_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_735_08 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0RD_1LE1RD_1LC0LE_0RG0LA_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA0LD_1RE1LD_1RC0RE_0LG0RA_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_735_09 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0LC_0LE1RE_0RF0LD_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD0RC_0RE1LE_0LF0RD_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_735_10 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0LC_1RE0RB_1LA0RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1LD0RC_1LE0LB_1RA0LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_735_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RC_0LD0LE_1RA1RC_---1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LC_0RD0RE_1LA1LC_---1LG_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_735_12 : ~halts (TM_from_str "1RB1RF_0RC0RB_0LD0RD_0LE---_1RA1LF_1RA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_735_13 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RC_1LC1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_1RA1LC_1RC1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_735_14 : ~halts (TM_from_str "1RB1RF_0RC1LF_0RD---_1LE0RE_1RD1RA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RF_0LD---_1RE0LE_1LD1LA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_735_15 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD0RE_1RE---_0LA0RF_1LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD0LE_1LE---_0RA0LF_1RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_735_16 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RC_0LE0LD_1RA1LE_0RG0RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LC_0RE0RD_1LA1RE_0LG0LB_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_735_17 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE0RF_0LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE0LF_0RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_735_18 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LE1RG_0LE0LA_1LE0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RE1LG_0RE0RA_1RE0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_735_19 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0RF_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0LF_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_735_20 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1LC_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1RC_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_735_21 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RC_1LC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LC_1RC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_735_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1LB_0RA---_1RB1RG_1RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1RB_0LA---_1LB1LG_1LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_735_23 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1LC_1RA1LE_1LD1LF_1RC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_735_24 : ~halts (TM_from_str "1RB1RF_1LC1RG_---0LD_1LE0LC_1LF0LF_0RG1RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_---0RD_1RE0RC_1RF0RF_0LG1LB_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
