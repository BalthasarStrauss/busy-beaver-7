(* BEC7_1603.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1603) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1603_00 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RF1LD_0LE1LA_1LB0RE_1RE0LE_---1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1603_01 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1LC_0LE0RD_0LA0LF_1RG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1603_02 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1LE0RC_1LA0LB_1LC1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1603_03 : ~halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1LE0RC_1LA0LD_1LC1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1603_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD1RA_1LA1RG_1LF1RE_1LB0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD1LA_1RA1LG_1RF1LE_1RB0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1603_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD1LC_1LA0RD_0LD1RE_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1603_06 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE0RD_0RB1RD_0LA0LE_1LG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE0LD_0LB1LD_0RA0RE_1RG1LA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1603_07 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE1RD_1RC0RC_1LF0LG_0RB1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE1LD_1LC0LC_1RF0RG_0LB1RA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1603_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LC_1LE0RD_1RF---_0LF1RG_0LC0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1603_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LC1RD_1RE1RC_1LA0RD_0LA1LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0RC1LD_1LE1LC_1RA0LD_0RA1RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1603_10 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RC_0RB1LE_0LA0LB_0LG1LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1603_11 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RA_0LE0LD_0RF1LC_1RG0RF_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LA_0RE0RD_0LF1RC_1LG0LF_0LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_1603_12 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LB_1RE0RC_0LA1LD_1LD1LG_1LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C D [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_1603_13 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD1LD_1RE0RC_0LA1LB_1LB1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E C D [0] [0] [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1603_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RG1RE_1LA0LE_---1LE_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1603_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA1LA_---1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1603_16 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0LA_1RE1LD_1LA0RE_---1LG_0LB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1603_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD---_1RE1RG_1LA0RD_0LA1LE_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD---_1LE1LG_1RA0LD_0RA1RE_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1603_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RD_0LE---_1LA0RB_0LA1LE_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1LD_0RE---_1RA0LB_0RA1RE_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1603_19 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RA1LD_0LE1LB_0RB1LF_0RA---_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1603_20 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LE1LA_1RF---_1LB0RF_0RF0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1603_21 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LD1LC_1RE1LE_1RF1LA_1RB0RF_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1603_22 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RE0RD_0LE1LF_0LA1RD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1603_23 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LF0RD_1RE1LD_0RB0RE_0LA0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1603_24 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1RA_1LE0RD_0LE1LF_1RB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_0LD1LA_1RE0LD_0RE1RF_1LB0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
