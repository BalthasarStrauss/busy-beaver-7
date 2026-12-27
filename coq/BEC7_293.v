(* BEC7_293.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 293) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_293_00 : ~halts (TM_from_str "1RB0RB_1LC0LF_0RD1LD_0LE0RG_0RA0LD_1RE0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RF_0LD1RD_0RE0LG_0LA0RD_1LE0RB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D E [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_293_01 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA1LE_1LD1RF_0RC0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA1RE_1RD1LF_0LC0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_293_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE0LE_0RG0RF_1RE1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE0RE_0LG0LF_1LE1RA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=0001 *)
Lemma bec7_293_03 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0RA_1LE1RA_1LF0LE_1RC1LG_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1LD0LA_1RE1LA_1RF0RE_1LC1RG_0RF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E E [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_293_04 : ~halts (TM_from_str "1RB0RC_0LC1LG_1LF0RD_1RE0RA_0RB1RD_1RE0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1RG_1RF0LD_1LE0LA_0LB1LD_1LE0RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_293_05 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LF0LD_0RE1LE_1LC---_1LA1LG_0LC0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_293_06 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RA1LC_1RE1RD_0LE0RF_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_1LA1RC_1LE1LD_0RE0LF_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_293_07 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1RB0LE_0RA1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1LB0RE_0LA1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_293_08 : ~halts (TM_from_str "1RB0RD_0RC1RF_0LD---_1LE1RD_1LA0LE_0RG0RD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_0RD---_1RE1LD_1RA0RE_0LG0LD_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_293_09 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE1RF_1RC0LF_---0RG_0RD0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_293_10 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RC1LB_0LE0RA_1LE0LF_1LB0LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_293_11 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LD0LC_1RE0LC_0RF0LA_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1RD0RC_1LE0RC_0LF0RA_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_293_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0RD_1RE0LD_0RB1RE_---1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_293_13 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF0RC_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_293_14 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG1RA_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG1LA_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_293_15 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA0RF_1LE1RD_0LA0LE_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA0LF_1RE1LD_0RA0RE_1RA1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_293_16 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RE_1LB1RD_1RF0RF_1RC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LE_1RB1LD_1LF0LF_1LC1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_293_17 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RC_1LA0LG_1LF1RE_0RC0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1LC_1RA0RG_1RF1LE_0LC0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_293_18 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RC_0RE0LG_1LF1RE_1LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LC_0LE0RG_1RF1LE_1RA0RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_293_19 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_0RB0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_293_20 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LE0LD_0RB0RE_0LF1LG_1LA0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_293_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE0LC_1RF0RE_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE0RC_1LF0LE_1LA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_293_22 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD0RG_1LA0RF_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD0LG_1RA0LF_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_293_23 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0RD_1LA1RG_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD0LD_1RA1LG_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_293_24 : ~halts (TM_from_str "1RB0RF_0LC0RA_0RD1RC_1LE1RG_1LF1LA_1RC0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_0LD1LC_1RE1LG_1RF1RA_1LC0RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.
