(* BEC7_1451.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1451) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1451_00 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0RD_0RE1RB_1LF1RD_0LA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0LD_0LE1LB_1RF1LD_0RA0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1451_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_1LE1RD_1LF0LE_1RC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LA_1RE1LD_1RF0RE_1LC0RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RE1LE_0LA0LA_1LG1LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1451_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1LE1LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1451_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LE_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1451_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RG1RE_1LA0LE_---1LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1451_06 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG0LG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RD_0LA0LE_1LA1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD0LB_1RE1LD_0RA0RE_1RA1RA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1451_08 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_0RE0RD_0LF1RB_1LE0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_09 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_10 : ~halts (TM_from_str "1RB0LG_0LC1LG_---1LD_0LE0RD_1RF1LA_1RD1LF_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1451_11 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1RC_1LE0RD_0LE1LF_1RF1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1LC_1RE0LD_0RE1RF_1LF1LB_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1451_12 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA0RF_---1LE_0RG1LB_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA0LF_---1RE_0LG1RB_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1451_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RA1LD_0RB1LF_0RB1RA_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF0LD_1RE0LD_0RE0RB_0LA0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_15 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LA0LD_1RE0LD_0RE0RF_0LB0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1451_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LF1LC_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1RD_1RB1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1451_18 : ~halts (TM_from_str "1RB0RA_0LB1RC_1RD---_1RE1LF_0LD0RA_1LD0LG_1RE0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1451_19 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LG1LB_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1451_20 : ~halts (TM_from_str "1RB0RA_0LC0LF_0LE1LD_0LC0LD_1RF---_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_21 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1LF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_22 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LG_1RF0LG_1RA1LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_23 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF0LD_1RE---_1LF0LC_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1451_24 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1LF_1LC0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
