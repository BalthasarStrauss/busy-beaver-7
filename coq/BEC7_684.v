(* BEC7_684.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 684) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_00 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE---_1RE0RF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE0LG_1RA1LE_1LF0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LE1LD_1RE---_0LF0RB_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LG1LD_0LE---_1RA1LE_1LB0RB_1LG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_684_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_0LE0LG_1LC0LE_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_684_05 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LF1LD_0LE0LF_0LC---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_684_06 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RC1LD_0LC0LE_1RA0LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_684_07 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RF0LD_1LE---_1LC0LG_1RA1LF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_684_08 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE0RG_1LG1RF_0RD---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE0LG_1RG1LF_0LD---_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_684_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_1RE0LF_---1LD_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_684_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_0LE0LB_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_11 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LB0LF_1RA1LE_0RG1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_12 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RF1LD_0LE0LA_1LB0LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_13 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0LE_0RB1LC_0LD1LF_1LG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_684_14 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_684_15 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RB_1LF0LE_---0LC_1RA1LF_0RC1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_684_16 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RF_1LE1RD_0RF0LE_0LD0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1RD1LF_1RE1LD_0LF0RE_0RD0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_684_17 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD1LE_1LE0LF_1LG1LC_1RA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_684_18 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LD_1RA1LC_1LG1LF_1RE0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_684_19 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LD1LE_1LB0LC_0LF1RA_0LG1RD_0RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_684_20 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RF_0LF1LE_---1LC_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_684_21 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1RF1RC_1LG1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_684_22 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RB---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LB---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=011 *)
Lemma bec7_684_23 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LD_1LE0LC_1LF1LC_1RB---_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_684_24 : ~halts (TM_from_str "1RB0RB_0RC1RB_1RD1RG_1LE1RD_0LF0LE_1RA1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1LD1LG_1RE1LD_0RF0RE_1LA1RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
