(* BEC7_942.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 942) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_942_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_0RG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_0LG0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_01 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LG_1RF---_1RD1LD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RG_1LF---_1LD1RD_1RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LD1RF_1RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RD1LF_1LG0LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_03 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1LG0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_---1RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_---1LG_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG0LC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LB1LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_942_07 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LC1LD_1RD1RE_0RA0RB_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_0RC1RD_1LD1LE_0LA0LB_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=1 *)
Lemma bec7_942_08 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD---_1LG1RE_1LF0RE_0LF0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD---_1RG1LE_1RF0LE_0RF0RG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F G [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_942_09 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_942_10 : ~halts (TM_from_str "1RB1RB_1LC1RE_---0LD_1LA0LC_0RE0RF_1LF0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_942_11 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_0LE1LC_0LF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_942_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_0RA1RE_1LF1RE_0LD0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_0LA1LE_1RF1LE_0RD0RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_942_13 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0LA_1LE1LG_0LG1LF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_942_14 : ~halts (TM_from_str "1RB1RC_0RC1LE_0LD0RB_1LE---_1LF0LB_1RA0LG_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_15 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_942_16 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD1LB_1LE1RD_1RF0LE_0RC0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD1RB_1RE1LD_1LF0RE_0LC0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_942_17 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA---_1LE1RA_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA---_1RE1LA_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_942_18 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1LC_0LE0RD_0LA1LF_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_942_19 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LD0LC_1RE0LB_1RF0RA_0RG0LE_0LB---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_942_20 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LC_1RE0LA_1LB1RD_---1RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RC_1LE0RA_1RB1LD_---1LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_942_21 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LC_1RA0RF_1LE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RC_1LA0LF_1RE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_942_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_942_23 : ~halts (TM_from_str "1RB1RD_1RC---_0LA1LF_1LE0RG_0LE1LC_0LA0RG_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0RA1RF_1RE0LG_0RE1RC_0RA0LG_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_942_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LB1LF_---0RG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.
