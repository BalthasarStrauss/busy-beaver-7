(* BEC7_1769.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1769) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1769_00 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RG1LD_0LE0LD_1RE0RF_1RB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LC_0LG1RD_0RE0RD_1LE0LF_1LB0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=00 d1=11 *)
Lemma bec7_1769_01 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_0LE0LD_0LF0RE_0RC0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_0RE0RD_0RF0LE_0LC0RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D F [0;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1769_02 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RC_0LD0LE_0RA0LF_1LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LA_1RD0LC_0RD0RE_0LA0RF_1RE0RG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D F [1;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1769_03 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD1RC_1LE0RC_0RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD1LC_1RE0LC_0LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1769_04 : ~halts (TM_from_str "1RB1RB_1LC0LB_1LD1LA_1RE1LD_1RF0RE_0RG---_0LB1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1769_05 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RC_1RG0RE_1LF1RE_0LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LC_1LG0LE_1RF1LE_0RD0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1769_06 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RD1RC_0RE---_1LF0RE_0LF0LG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_0LD1LC_0LE---_1RF0LE_0RF0RG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1769_07 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1LE_0LG1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1RE_0RG1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1769_08 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0RD_1LE1RD_0LC0LE_1LG1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA0LD_1RE1LD_0RC0RE_1RG1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1769_09 : ~halts (TM_from_str "1RB1RC_1LC---_0LD1RA_1LD1LE_1RF0LE_0RF0RG_1LB1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1769_10 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LD_---0RA_1RB1LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RD_---0LA_1LB1RG_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1769_11 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RF_0RE0RG_0LC1RE_1LB0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LF_0LE0LG_0RC1LE_1RB0LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1769_12 : ~halts (TM_from_str "1RB1RD_0LC---_0RD1RC_1LE0RB_0RA1RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_0LD1LC_1RE0LB_0LA1LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1769_13 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD1RA_1RE1RG_1LF---_0LB1LF_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1LD1LA_1LE1LG_1RF---_0RB1RF_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1769_14 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LC0LA_1LE0RG_---0LF_0LE1LB_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LG_1RC0RA_1RE0LG_---0RF_0RE1RB_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1769_15 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1RE1LF_0LE1LA_---1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1LE1RF_0RE1RA_---1LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1769_16 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1RD_0RF1RE_1LB1RE_0RG---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1LD_0LF1LE_1RB1LE_0LG---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1769_17 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RD0LC_1LE0RB_1LF0RB_1LB1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0LD0RC_1RE0LB_1RF0LB_1RB1RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1769_18 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA1LE_1LC0RF_1LD0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA1RE_1RC0LF_1RD0LG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1769_19 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LG0LF_---1LD_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1769_20 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1RB0LF_1RE1LD_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_1769_21 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RD_1LF1LE_1RC0LE_0RB1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LD_1RF1RE_1LC0RE_0LB1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1769_22 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RF_0RG1LE_1RC0LE_1RA---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LF_0LG1RE_1LC0RE_1LA---_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1769_23 : ~halts (TM_from_str "1RB1RE_0LB1LC_0LD1LD_1RA0LC_---1LF_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1769_24 : ~halts (TM_from_str "1RB1RE_0LC0LB_1LE0LD_1LB1LG_1RF1LE_0RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;0] [0;0] [1] [1] 5000%N. Qed.
