(* BEC7_838.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 838) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_838_00 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD0RF_---1RB_1LB0LE_1RG0RF_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_838_01 : ~halts (TM_from_str "1RB1LC_1RC1LG_1RD0LA_1RE1LD_1LF0RE_1RG1RA_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_838_02 : ~halts (TM_from_str "1RB1LD_0LB1RC_0LA---_1RD1RE_0RF0RG_1LA1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0RA---_1LD1LE_0LF0LG_1RA1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_838_03 : ~halts (TM_from_str "1RB1LD_0LC1LD_1RA0LB_1LC0RE_1RD1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RD_1LA0RB_1RC0LE_1LD1LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_838_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD1RE_0LA1LF_0RF---_1LG0LC_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_838_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LD_1LA1LE_0LG0RF_---0RE_0LD---") c0.
Proof. solve_bec7_vm 1000%N 2%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_838_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1LE_0LF1LE_1RB1LE_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_838_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RC_0LE0RD_1LF0LG_1RB1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_838_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LF_0LA1LE_0LG1LF_1RB1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_838_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LG_0LA1RE_0LF---_---1LC_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_838_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1LG0LA_1RC1RF_1LD0LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_838_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_1LA0RC_1LF0LD_1LG0LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_838_12 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LG1RE_0LF1LE_1RB0RD_0LC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_838_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_0LF0LG_0RG1LC_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_838_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0RF0LE_1LC0LF_---1LG_1LB0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_838_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RG0LE_1LB0LF_1RD1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_838_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1RE0LG_1LA1RF_---1RE_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_838_17 : ~halts (TM_from_str "1RB1LD_1RC1LE_0LD1LB_1RF0LC_1LD0RG_---0RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RE_0RD1RB_1LF0RC_1RD0LG_---0LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_838_18 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LF_1RE0LD_1RC1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RF_1LE0RD_1LC1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_838_19 : ~halts (TM_from_str "1RB1LD_1RC1RF_0RD1RE_1LB1LA_0LA0RG_---0LD_0LD0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_838_20 : ~halts (TM_from_str "1RB1LE_0LB1RC_0LD0RF_0RG1RE_1LA0RD_---1LA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB1LC_0RD0LF_0LG1LE_1RA0LD_---1RA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_838_21 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LG1LA_1RB0RD_1LF0LE_1LC1RC_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_838_22 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RD_1LF0LB_1RG0LE_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_838_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RC_1LA0LG_0LF1RE_0RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_838_24 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD1LC_0LA0RG_1LF---_1LB0LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
