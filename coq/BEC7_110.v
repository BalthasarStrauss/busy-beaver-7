(* BEC7_110.v — 23 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 110) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_110_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RD1RF_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LD1LF_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_110_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC0LD_1RA1RG_1LD1RE_1RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RC0RD_1LA1LG_1RD1LE_1LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_110_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_0LC1LB_1RB1RA_0RG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_0RC1RB_1LB1LA_0LG---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_110_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RF_1RB0LA_0RG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LF_1LB0RA_0LG0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_110_04 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RD_1LA1RE_0RF1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LD_1RA1LE_0LF1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_110_05 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD1LA_1RA1LE_1RC0LE_0RG0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD1RA_1LA1RE_1LC0RE_0LG0LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_110_06 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD---_0RE0LD_1LC1RB_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD---_0LE0RD_1RC1LB_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_110_07 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_1RA0LE_0LD1LC_0RG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LB_1LA0RE_0RD1RC_0LG1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_110_08 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RD1LB_1LE0RB_0RF1RC_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LD1RB_1RE0LB_0LF1LC_1LG1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_110_09 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0LC_1RE1LC_1RF0RE_1LB1RA_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_110_10 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RB_0LE---_1LF0LD_1LG0LB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1LB_0RE---_1RF0RD_1RG0RB_1RA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_110_11 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0LF_1LE1RD_0RC0LE_0RA---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD0RF_1RE1LD_0LC0RE_0LA---_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_110_12 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA1RC_1RE0RG_0RF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA1LC_1LE0LG_0LF---_0RF0RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_110_13 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RA_1LB1LB_1LF1RE_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LA_1RB1RB_1RF1LE_1RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_110_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_0RB1RF_0LC1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_0LB1LF_0RC1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_110_15 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_1LB0LD_0RB0RF_1RA0RF_---0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D F A [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_110_16 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_1LF1LC_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_1RF1RC_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_110_17 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1RB_1RF0RF_0RA1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1LB_1LF0LF_0LA1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_110_18 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1LE0LD_0RE1RF_0RG0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1RE0RD_0LE1LF_0LG0LB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_110_19 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RD_1RA1RE_1LF0RE_0LF1LD_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LD_1LA1LE_1RF0LE_0RF1RD_0LC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_110_20 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RA_1RE1RD_1LB0RD_0LB1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1LA_1LE1LD_1RB0LD_0RB1RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_110_21 : ~halts (TM_from_str "1RB1RG_1RC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_110_22 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_0RA1LE_1RC0LE_---1RA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_0LA1RE_1LC0RE_---1LA_1RC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
