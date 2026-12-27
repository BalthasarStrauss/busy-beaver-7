(* BEC7_624.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 624) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_624_00 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RF0RD_0LB1RE_0LA0RE_1RE1LF_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_624_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD1RC_1LA0LE_0LF1LD_0LG0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_624_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RD0LC_0LE0RE_1RF1LC_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LD0RC_0RE0LE_1LF1RC_1LA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_624_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RC0RG_0LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_624_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0LF0LG_0RG1LC_1LA1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_624_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LB0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_624_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LE0LE_1LF0LG_1LA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_624_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LG0LE_1LA0LF_0RB1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_624_08 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA0RC_1RE0LD_1LE0LB_1LB0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_624_09 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_1RG1RF_1LB1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_1LG1LF_1RB1LC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_624_10 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LC1LA_1RE1LD_---0RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LD_0RC1RA_1LE1RD_---0LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_624_11 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LC_0RE0RD_0LF0RA_1LG0LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_624_12 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD1LD_1LE---_0LF0LE_1LA1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1011 *)
Lemma bec7_624_13 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0LA_1LB0RC_1LA0LF_1LG1RE_---0LA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_624_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LF_1LA0LF_1LD0RG_0LC---_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RF_1RA0RF_1RD0LG_0RC---_1LE0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G F F [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_624_15 : ~halts (TM_from_str "1RB1LE_0RC1LF_0RD0RB_1LD0LE_0LA1LE_0RG0LE_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_624_16 : ~halts (TM_from_str "1RB1LE_1LC1LD_---0LD_1RA1LB_1RF0LE_0RF1RG_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_624_17 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_1LE1RC_1LA0LE_1RE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_1RE1LC_1RA0RE_1LE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_624_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RC_0RD0LA_1LF0LE_0LG0LA_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_624_19 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0LA1LD_1LF1LD_0LG---_0LB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_624_20 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LA_1LB0RC_---1RB_0LB1LG_0LB0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_624_21 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RC_0LA1RC_1LG0LF_1LB0LF_---0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C D [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_624_22 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD0RD_0RE1RD_1LF1LC_1LG---_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD0LD_0LE1LD_1RF1RC_1RG---_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_624_23 : ~halts (TM_from_str "1RB1LF_0LC0RD_0LE1LA_1LC0RG_1RA1LB_1LA---_1RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_624_24 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LF1LD_1RB1LB_1RA0RB_1LA0RG_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [1] [0] [0;1] [1;1] 5000%N. Qed.
