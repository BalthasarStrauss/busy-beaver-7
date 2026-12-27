(* BEC7_1684.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1684) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1684_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LG_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1684_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF0LD_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1684_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_0RB1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1684_03 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD0RC_0LE0LC_1LA0RD_---1LE_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1684_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RA0LD_1LE1LD_0LC1RG_0RB---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1684_05 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LC1LA_1RF1LF_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0011 *)
Lemma bec7_1684_06 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_0RE0LA_1RF1LC_1LE1RA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_0LE0RA_1LF1RC_1RE1LA_0RC1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1684_07 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RF_0RE0LG_1RF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LF_0LE0RG_1LF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1684_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LC0LD_1RA0LF_1RB0LE_---1LD_1RE1LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1684_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0RC_0LD1LE_1RF0RA_0LD1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0LC_0RD1RE_1LF0LA_0RD1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1684_10 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD0LE_1RF1LE_1RB0RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1684_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF1LD_0RD0LE_1RA1LE_0LE---_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1684_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA1LD_0LB1LF_0RB1RA_1LE---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1684_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_1LE1RB_1LF1RA_0RB1RE_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1684_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF1LA_1RE0LD_0RE0RB_1RB1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1684_15 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD1LB_1LE0LD_1LA1LE_1RB0RF_---0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1684_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1LE_0RD0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1684_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RF1LE_1RB0LF_1RC0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1684_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_0RE1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1684_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_1RB1LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1684_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RD_0LC1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1684_21 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_0RB0LC_1LG0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1684_22 : ~halts (TM_from_str "1RB0RA_0LC0RG_---0LD_0RE1RG_0LF1RA_1LG1LF_1RE0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1684_23 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_1LB0RA_1RA1LG_1RA1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1684_24 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LD1LC_0LE0LE_0LF1LE_1RG1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
