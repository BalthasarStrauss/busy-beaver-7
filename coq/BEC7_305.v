(* BEC7_305.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 305) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_305_00 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LF_1LE0RC_1RG1LD_1LC0LD_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_305_01 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LA_1RE0RD_1LF1RB_0LB0LG_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_305_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1RF0LE_1LD0LE_0RB1LB_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1LF0RE_1RD0RE_0LB1RB_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_305_03 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_0LE0RD_1LB1LF_1RC0LF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_0RE0LD_1RB1RF_1LC0RF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_305_04 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA0RE_0LF0LB_1LG0LF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_305_05 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LG0LF_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_305_06 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RG1RE_1LF0LE_1RB0LG_0LA1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_305_07 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1RG_1LE1RC_0LF1LE_0RA0LE_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD1LG_1RE1LC_0RF1RE_0LA0RE_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_305_08 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RC_0RE0LD_0LC1RF_0RG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LC_0LE0RD_0RC1LF_0LG0LA_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_305_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_0LD1LC_1RC1RA_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LB0RE_0RD1RC_1LC1LA_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_305_10 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1RB_1LE1RA_0RE1LB_1RE0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_305_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RB0LE_0LD1LF_1LD0RB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LB0RE_0RD1RF_1RD0LB_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_12 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1RC_1LE1RF_1LA0RF_1RC1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1LC_1RE1LF_1RA0LF_1LC1LG_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_305_13 : ~halts (TM_from_str "1RB0LA_0LC0LD_1RG0RD_1LE0RF_1LA1RE_1RC1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1LG0LD_1RE0LF_1RA1LE_1LC1LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_305_14 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RB1LC_0RE0RG_1RF---_1LA1RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_1LB1RC_0LE0LG_1LF---_1RA1LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---0RF_1LA1LG_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---0LF_1RA1RG_1LG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_305_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LG1RF_0RE0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RG1LF_0LE0LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0RD1RF_1RB0RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0LD1LF_1LB0LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RB1RF_1RB0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LB1LF_1LB0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LE_1RF0RD_---0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RE_1LF0LD_---0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RA_1RC0LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LA_1LC0RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_21 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_0RG1RF_1RB0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_0LG1LF_1LB0RC_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_305_22 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RG_1RB1RF_1LF0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LG_1LB1LF_1RF0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_305_23 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LF0RG_0RC1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RF0LG_0LC1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_305_24 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0LC_1RE1LC_0RF0RE_1LG1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [0] [0;1] [1;1] 5000%N. Qed.
