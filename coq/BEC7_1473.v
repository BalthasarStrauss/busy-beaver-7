(* BEC7_1473.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1473) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1473_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD1RB_1LE1RD_0LA0LE_1RA1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD1LB_1RE1LD_0RA0RE_1LA1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1473_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RA0LE_---1LF_0LA0LG_1LA1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1473_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1RF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1473_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_0RB1LE_0LA0LC_1LG1LB_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1473_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1LG0RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1473_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0LA_1LG1LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1473_06 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD0LA_1LE0RC_1LC---_0LB1LG_0RB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1473_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LF_1RE1RG_1LA0RB_0LC1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0RF_1LE1LG_1RA0LB_0RC1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1473_08 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1473_09 : ~halts (TM_from_str "1RB0LG_0LC---_1RE1LD_1LC0LA_0RF0RE_1RA1RC_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1473_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LG0LD_1RE1LF_1RA1LG_---1LB_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1473_11 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_0RB---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1473_12 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LG0LD_1LE1LB_1RF---_0RB1RA_1LA0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1473_13 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1473_14 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1RE1LA_1RF0LB_1LB0RF_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1473_15 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_0RE1LA_1RF1RE_1LD0RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LD_0LE1RA_1LF1LE_1RD0LF_1RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1473_16 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0RF_0RE1RG_1RF---_1RC1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0LF_0LE1LG_1LF---_1LC1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1473_17 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LC1LD_1RD1RE_0RF0RB_1LA1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LB_0RC1RD_1LD1LE_0LF0LB_1RA1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1473_18 : ~halts (TM_from_str "1RB0LG_1RC0LG_1RD0RE_1LE---_1LB0RF_1RE1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RG_1LD0LE_1RE---_1RB0LF_1LE1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1473_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_0LF0LE_1LA0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1473_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF0LE_1LF0RE_0LA---_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1473_21 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RE1LD_0LB0RG_1LE1LF_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1473_22 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RD1LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1473_23 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LD1LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1473_24 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_1LG1LB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
