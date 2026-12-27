(* BEC7_1753.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1753) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1753_00 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RC_1RE1RF_0RA1RF_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LC_1LE1LF_0LA1LF_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1753_01 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1RB_1RG1LE_0LF0RF_---1LA_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1LB_1LG1RE_0RF0LF_---1RA_1LE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1753_02 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RE_0LE---_0LA1LA_1RG1LC_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LE_0RE---_0RA1RA_1LG1RC_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1753_03 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RD_1LA1RE_1LB0RG_1RA0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LD_1RA1LE_1RB0LG_1LA0RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1753_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1RF_1RB0LF_1RG1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1LF_1LB0RF_1LG1RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1753_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_0RE1RG_---1LF_1LA0RA_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_0LE1LG_---1RF_1RA0LA_0RG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1753_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LG_---1RF_1RB0RD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RG_---1LF_1LB0LD_0LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1753_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RB_0RG1RF_1LD0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LB_0LG1LF_1RD0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1753_08 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RD_1LA1RE_1LB1RF_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LD_1RA1LE_1RB1LF_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_1753_09 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0LD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1753_10 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_0RD1RF_1RB0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_0LD1LF_1LB0RC_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1753_11 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_1RB1RF_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_1LB1LF_1LB0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1753_12 : ~halts (TM_from_str "1RB0LA_1LC---_1LG1RD_0RF0LE_1LA1LF_1RC0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RG1LD_0LF0RE_1RA1RF_1LC0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=01 *)
Lemma bec7_1753_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RD1LB_1RG1RE_1RB1LE_---0RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LD1RB_1LG1LE_1LB1RE_---0LG_1RA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A B [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1753_14 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RE1LD_1LA1RE_1RD0RF_0RG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RB_0LE1RD_1RA1LE_1LD0LF_0LG0LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1753_15 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1RF0LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=001 *)
Lemma bec7_1753_16 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RA_1LE0LD_0LF0LA_1RD1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LA_1RE0RD_0RF0RA_1LD1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1753_17 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RG_0LB1LF_0RG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LG_0RB1RF_0LG---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1753_18 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD1RC_1LE1RF_0LA1LD_0LG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1753_19 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1RC_0RE0LD_0LC0RB_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1LC_0LE0RD_0RC0LB_1LC0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=01 d1=1 *)
Lemma bec7_1753_20 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1LF_1RE0LD_0RE0RB_1LG1LC_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E B [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1753_21 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RE0RE_1LF0RD_0LE0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1753_22 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0RG_1LG1RF_---0RA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0LG_1RG1LF_---0LA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1753_23 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD0RE_0RA1LD_0RF1RB_1RG---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD0LE_0LA1RD_0LF1LB_1LG---_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1753_24 : ~halts (TM_from_str "1RB0LD_0LC1RC_1LA0RC_---1LE_1LF0LE_1RG0LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
