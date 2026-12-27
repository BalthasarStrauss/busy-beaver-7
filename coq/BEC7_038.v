(* BEC7_038.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 38) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_038_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RD0LC_0RD1RE_1LA1LC_0LG1LA_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_038_01 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD1LG_1RE0RD_0LB1RD_---0LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_038_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1LE---_0LC0RF_1RA1LA_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_038_03 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0LG_1RE1LD_0RF0RE_0LG0RD_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_038_04 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD0LC_1RE1LC_0LF0RE_1LA0LB_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_038_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RA1RF_1RG1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LA1LF_1LG1LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_038_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE1LD_1LC0LD_0RF1LG_---0RA_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE1RD_1RC0RD_0LF1RG_---0LA_0LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_038_07 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE1RG_1LB1RE_1LB0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE1LG_1RB1LE_1RB0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_038_08 : ~halts (TM_from_str "1RB1RD_0RC1LF_1RD---_0RE0RD_1RF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RF_1LD---_0LE0LD_1LF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_038_09 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LE0LF_1LC0RE_1RG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RE0RF_1RC0LE_1LG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_038_10 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LD1RA_1LA0LD_0RG1LF_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RB_1RD1LA_1RA0RD_0LG1RF_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_038_11 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1LB1RD_0RF1LC_0RG---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1RB1LD_0LF1RC_0LG---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_038_12 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD0RG_1LB1RD_1LF0RE_0LF0LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1RD0LG_1RB1LD_1RF0LE_0RF0RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_038_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1LB0RE_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1RB0LE_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_038_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_0RB1RA_0RB---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_0LB1LA_0LB---_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_038_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_1LF0RA_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_1RF0LA_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_038_16 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RE_0LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LE_0RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_038_17 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD1RC_1LE1RA_1LB0RG_1RC0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD1LC_1RE1LA_1RB0LG_1LC0LE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_038_18 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD1RG_1LE1RA_1LB0RB_1LC0RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD1LG_1RE1LA_1RB0LB_1RC0LE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_038_19 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD0LB_0RE1RA_1LC0RF_1RE1RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD0RB_0LE1LA_1RC0LF_1LE1LF_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_038_20 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RF_0RE1RD_1LF0RA_1LB1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LF_0LE1LD_1RF0LA_1RB1RD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_038_21 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RC_0LE0LD_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LC_0RE0RD_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_038_22 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0RA_1RF0LE_0RC---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_1RE0LA_1LF0RE_0LC---_0RC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_038_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_0LC0RG_1RF0RD_0RA1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_0RC0LG_1LF0LD_0LA1RE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_038_24 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RE1LD_1RF0RF_0RA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LE1RD_1LF0LF_0LA1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
