(* BEC7_573.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 573) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_573_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RF_0RD---_0RG0LB_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LF_0LD---_0LG0RB_1RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_573_01 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1RC_1LE0LD_0RA0RF_1RG0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1LC_1RE0RD_0LA0LF_1LG0RG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_573_02 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LC1LD_0LF0LA_1RB1LE_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_573_03 : ~halts (TM_from_str "1RB1RE_1RC0RE_0RD0RG_1LA---_1LF0RE_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_0LD0LG_1RA---_1RF0LE_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_573_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0LD_0LD1LA_1LD0RF_0RE---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_0LD0RD_0RD1RA_1RD0LF_0LE---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_573_05 : ~halts (TM_from_str "1RB1RE_1RC1LF_0RD0LA_1LB0RC_0LB0LG_0LB1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_573_06 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD0LA_1LA0RG_1LF0RE_0LF0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0LD0RA_1RA0LG_1RF0LE_0RF0RC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_573_07 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD0RD_1LA0RG_1LF0RE_0LF0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0LD0LD_1RA0LG_1RF0LE_0RF0RA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_573_08 : ~halts (TM_from_str "1RB1RE_1RC1RF_0RD0RG_1RE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0LD0LG_1LE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_573_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE0RG_1RA0LC_0LE1RE_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0RA1RD_1RE0LG_1LA0RC_0RE1LE_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_573_10 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RE1LA_0RE---_1LC1RE_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_1LE1RA_0LE---_1RC1LE_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_573_11 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LC0LD_1LA1LD_0RA0RG_1LC0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LE_0RC0RD_1RA1RD_0LA0LG_1RC0LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_573_12 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0LC_0LE1RE_1RD0RF_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD0RC_0RE1LE_1LD0LF_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_573_13 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1LD1LE_---1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1RD1RE_---1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=00 d1=1 *)
Lemma bec7_573_14 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE1LC_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE1RC_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=11 *)
Lemma bec7_573_15 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0RC_1LE1RB_---1LF_0LF0LA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD0LC_1RE1LB_---1RF_0RF0RA_0RA0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F A [0;1] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=00 d1=1 *)
Lemma bec7_573_16 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD1RC_1LB---_1LC1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD1LC_1RB---_1RC1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_573_17 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD0LE_1RD1LC_1RA0LC_1RG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RF_1RD0RE_1LD1RC_1LA0RC_1LG0LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_573_18 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE1RE_1RB0LE_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE1LE_1LB0RE_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_573_19 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE1RB_1RB0LE_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE1LB_1LB0RE_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_573_20 : ~halts (TM_from_str "1RB1RF_0RC1RE_0RD1RE_1LE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_0LD1LE_1RE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_573_21 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0LC_0RB0RC_0RF---_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD0RC_0LB0LC_0LF---_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_573_22 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RE_1RB0LE_0LC0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LE_1LB0RE_0RC0LD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_573_23 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_0RE0LC_1RA0RG_0RD0RE_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_0LE0RC_1LA0LG_0LD0LE_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_573_24 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_0LC1LG_0RE1LF_1RA1RG_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
