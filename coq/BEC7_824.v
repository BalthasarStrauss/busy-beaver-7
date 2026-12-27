(* BEC7_824.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 824) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_824_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0LE_0LA1LC_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_824_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LF_1LE0RC_0LG1RC_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_824_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RB_0LE1LA_1RA0LF_---1LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_824_03 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_0RE1RD_1LF1RE_0LA0LF_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD---_0LE1LD_1RF1LE_0RA0RF_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_824_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0LA_0LE1LD_1RF0LD_1RB0RB_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_824_05 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD1RE_1LB1LD_0LF0RE_1LA---_0RE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_824_06 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RE1LD_1LC0LF_1RA0RB_---0LG_1LB1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_824_07 : ~halts (TM_from_str "1RB1RA_0LC1LB_0LF1LD_1LE1LF_1LF---_1RG0LC_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_824_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RA0RF_1LE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LA0LF_1RE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_824_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_824_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RB0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LB0LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_824_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LC0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_824_12 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA1LD_1RB0LD_1RE1RF_---0RG_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LA1RD_1LB0RD_1LE1LF_---0LG_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_824_13 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD0RG_1LE0RC_1RA0LF_0LE1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD0LG_1RE0LC_1LA0RF_0RE1RD_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_824_14 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RB_1RA0LE_0LG1LC_1RC1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LB_1LA0RE_0RG1RC_1LC1RA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_824_15 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RB_1RB0LE_0LG1LC_1RC1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LB_1LB0RE_0RG1RC_1LC1RA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_824_16 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RC_0RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_824_17 : ~halts (TM_from_str "1RB1RB_1LC0LD_1LE1LD_0LB0RE_1RF1LE_1LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_824_18 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD0LC_1RE0RG_1RA1RF_0RD---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD0RC_1LE0LG_1LA1LF_0LD---_0LD0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_824_19 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RG_1RA0LE_0LD1LC_1RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LG_1LA0RE_0RD1RC_1LG---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_824_20 : ~halts (TM_from_str "1RB1RC_0RC1RB_1RD0RG_0LE0LA_1LF0RE_0LF1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LB_1LD0LG_0RE0RA_1RF0LE_0RF1RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_824_21 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD1RC_1RB1RF_1LA---_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD1LC_1LB1LF_1RA---_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_824_22 : ~halts (TM_from_str "1RB1RC_1LA---_0RF0LD_0LC1LE_1LC0RG_1RG0RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LF0RD_0RC1RE_1RC0LG_1LG0LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_824_23 : ~halts (TM_from_str "1RB1RC_1LA1LG_1LE0RD_0RC---_0RA1LF_0LE0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_1RE0LD_0LC---_0LA1RF_0RE0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_824_24 : ~halts (TM_from_str "1RB1RC_1LC1RA_0RG1LD_1RA1RE_1LF0RE_0LF0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_0LG1RD_1LA1LE_1RF0LE_0RF0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.
