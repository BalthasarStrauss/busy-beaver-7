(* BEC7_1714.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1714) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1714_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_1LC1RE_0LG1RA_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0LE0RD_1RC1LE_0RG1LA_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1714_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RC_0LE0LD_1RE0RF_1LD0RG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LC_0RE0RD_1LE0LF_1RD0LG_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1714_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RF_0LD0LE_1RA1RF_1LD0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LF_0RD0RE_1LA1LF_1RD0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1714_03 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF0RC_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1714_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB1LE_1RB1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1714_05 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1LB0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1714_06 : ~halts (TM_from_str "1RB---_1RC1RA_1LC1RD_0RG0LE_0RA1LF_0LE0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RC1LD_0LG0RE_0LA1RF_0RE0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B F E [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1714_07 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LD_1LE1RA_0RE1LB_1RE0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1714_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LD0LE_1RG1RF_0RC1LB_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_0RD0RE_1LG1LF_0LC1RB_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1714_09 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1RD_1RF0RG_1RD0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1LD_1LF0LG_1LD0LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1714_10 : ~halts (TM_from_str "1RB0LA_0LC---_0LG1LD_1RE0RF_1RG1RF_0RD0LC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0RG1RD_1LE0LF_1LG1LF_0LD0RC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1714_11 : ~halts (TM_from_str "1RB0LA_0LC---_0LG1LD_1RE0RF_1RG1RF_0RD0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0RG1RD_1LE0LF_1LG1LF_0LD0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1714_12 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RD1RC_1LE1RE_1LA1RF_1RC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RE_0LD1LC_1RE1LE_1RA1LF_1LC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1714_13 : ~halts (TM_from_str "1RB0LA_0LC0RC_0LF1RD_1RE---_0RB0RE_0RG1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1714_14 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RG1LA_1RE---_1RF1RC_1RB1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LG1RA_1LE---_1LF1LC_1LB1LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1714_15 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1RC_1LE1LF_1RC1LA_1RF0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LD1LC_1RE1RF_1LC1RA_1LF0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1714_16 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1RC_1LE1RE_1LA1RF_1RC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1LC_1RE1LE_1RA1LF_1LC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1714_17 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1LF1LF_1LA0LB_0RD1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1714_18 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RE_1LA1RD_1LA0RE_1LC1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LE_1RA1LD_1RA0LE_1RC1LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1714_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1RB1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1LB1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1714_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_1RF0LC_0LF0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_1LF0RC_0RF0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1714_21 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB0RF_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB0LF_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1714_22 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LB0LB_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RB0RB_0LD1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1714_23 : ~halts (TM_from_str "1RB0LA_1LC---_0LG1LD_0RE0LG_1RF1RE_1LG0RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RG1RD_0LE0RG_1LF1LE_1RG0LC_0LF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1714_24 : ~halts (TM_from_str "1RB0LA_1LC---_1LG1LD_0RE0LG_1RF1RE_1LG0RD_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RG1RD_0LE0RG_1LF1LE_1RG0LD_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.
