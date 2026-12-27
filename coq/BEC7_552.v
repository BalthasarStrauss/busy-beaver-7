(* BEC7_552.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 552) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC0LD_1RA1LD_0RF0RG_1RB1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC0RD_1LA1RD_0LF0LG_1LB1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_01 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1LD_1RF1LF_---0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1RD_1LF1RF_---0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_552_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LC1LB_1LE1RC_1RB0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0RC1RB_1RE1LC_1LB0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_552_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LE0LD_0RA0RG_0RA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_1RE0RD_0LA0LG_0LA---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_04 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LG_1LA1RD_1LF0RE_0LF0LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RG_1RA1LD_1RF0LE_0RF0RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_552_05 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_0LA1LD_0LF0LD_1LA1LG_1LE1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_06 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LD1RE_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RD1LE_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_552_07 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RC_1LE0LD_0RA1LF_0RC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LC_1RE0RD_0LA1RF_0LC0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_552_08 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RB_1LE0LE_1RF0LD_1LC0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LB_1RE0RE_1LF0RD_1RC0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_552_09 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RA_1LE0LD_0LF0LA_1LA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD1LA_1RE0RD_0RF0RA_1RA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_552_10 : ~halts (TM_from_str "1RB1RE_1RC1LB_0LD0RC_0RB0LA_1LF---_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_11 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1LE0LD_1RA0RC_0RG1RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RD1LC_1RE0RD_1LA0LC_0LG1LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_12 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0RD_0RE1RD_1LF1RE_0LG0LF_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA0LD_0LE1LD_1RF1LE_0RG0RF_1LC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_13 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA1RD_1LE0RD_0LE1LC_0RB0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA1LD_1RE0LD_0RE1RC_0LB0RA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_552_14 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RA0LD_1LE0LA_1LC1LD_0RB0RF_---1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_15 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD1LE_1RF1RC_1LD1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD1RE_1LF1LC_1RD1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_552_16 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_0RG0RF_1RE0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_0LG0LF_1LE0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_552_17 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD0RE_1LB---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_1RD0LE_1RB---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_552_18 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE0RG_0LE0LA_1LE0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE0LG_0RE0RA_1RE0LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_552_19 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LB1RD_0LB0LD_0RF---_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_1RB1LD_0RB0RD_0LF---_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_552_20 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1LC_1RA1LE_1LD0LA_1LF0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_552_21 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_0LE1LB_0LB0LD_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LA0RD_0RE1RB_0RB0RD_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_552_22 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1RF---_1LG0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1LF---_1RG0LC_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_552_23 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RG0LD_1RE0LC_1LA1RG_0RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LG0RD_1LE0RC_1RA1LG_0LE0LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_552_24 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RF_1LB0LA_0RG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LF_1RB0RA_0LG0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
