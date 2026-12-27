(* BEC7_1595.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1595) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1595_00 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0RA_1LB0LE_---0LF_0LG1LC_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD0LA_1RB0RE_---0RF_0RG1RC_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1595_01 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD1RG_1RE1RD_1LB0RD_0LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD1LG_1LE1LD_1RB0LD_0RB1RE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1595_02 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RB_0RF0LE_0LD1LC_0LG1LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD0LB_0LF0RE_0RD1RC_0RG1RA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1595_03 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD0RA_1LE---_1LF1RE_0LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LB_1LD0LA_1RE---_1RF1LE_0RG0RF_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1595_04 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD0RA_1RE---_1LF1RE_0LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LB_1LD0LA_1LE---_1RF1LE_0RG0RF_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1595_05 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD1RA_1RG1LE_0LE1LF_0RC0LC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD1LA_1LG1RE_0RE1RF_0LC0RC_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [0;0] [0;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1595_06 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE1RC_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE1LC_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1595_07 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_0RA1RE_1LF1RE_0LD0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_0LA1LE_1RF1LE_0RD0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1595_08 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RB1RF_0RG1LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LB1LF_0LG1RB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1595_09 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1LG_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1RG_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1595_10 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1595_11 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA1RD_1LE0RD_0LE0LC_---1RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA1LD_1RE0LD_0RE0RC_---1LG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1595_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RE1LD_1LC0LD_---0RB_1RG0RB_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1LE1RD_1RC0RD_---0LB_1LG0LB_1LA1LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1595_13 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RE0RF_1LB1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LE0LF_1RB1LG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1595_14 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LE_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RE_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1595_15 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LC0LD_0LE---_1RF1LE_1LG0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LB_0RC0RD_0RE---_1LF1RE_1RG0LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1595_16 : ~halts (TM_from_str "1RB1RC_1RC0RF_1RD1LE_1LA0LF_1LG0LD_0RB0LC_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1595_17 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RD1LC_1LE0LB_1RD0RG_1RA0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LF_0LD1RC_1RE0RB_1LD0LG_1LA0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1595_18 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA1LE_1LC0LF_0RF0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA1RE_1RC0RF_0LF0LG_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1595_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LF0LD_1RE0RA_1LF1RE_0RB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LG_1RF0RD_1LE0LA_1RF1LE_0LB0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1595_20 : ~halts (TM_from_str "1RB1RD_1RC0LG_0RD---_1LE0RA_1LF1RE_0LG0LF_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RG_0LD---_1RE0LA_1RF1LE_0RG0RF_0LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1595_21 : ~halts (TM_from_str "1RB1RD_1RC0RD_0RD---_1LE0RA_1LF1RE_0RG0LF_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_0LD---_1RE0LA_1RF1LE_0LG0RF_1RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1595_22 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RF_1RE0LF_1LD1LG_0RB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA1LF_1LE0RF_1RD1RG_0LB0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1595_23 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE---_1LB0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1595_24 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0RC_1LB0LF_1LB1RF_0LG0LE_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
