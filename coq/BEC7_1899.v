(* BEC7_1899.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1899) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_00 : ~halts (TM_from_str "1RB0LG_0LC---_1LF1LD_1RE0LD_0RE0RC_1LA1RG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1899_01 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1LD_1LC---_0LF0LC_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1899_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RE1RD_1RC---_1LF1RE_0LA0LF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_0LE1LD_1LC---_1RF1LE_0RA0RF_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1899_03 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1RC1LA_1RF---_1LB0RF_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1899_04 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1LC_1RE0RD_0LB0LD_0LA1LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1899_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RD_0RB1RD_1LA1LF_---0LA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1899_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF1LA_0RB1LE_1RB0LC_0LE---_1LA1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1899_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LC_1RA0LF_0RB1RA_---1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1899_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF0LD_1LA1RF_1LC---_1RD0RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF0RD_1RA1LF_1RC---_1LD0LF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_09 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1LC_1LE---_1RF1LE_0RG0RF_1LE1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD1RC_0RB0LD_0RD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD1LC_0LB0RD_0LD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1899_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD0RD_1LA0RF_1RF---_1RD1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0LD0LD_1RA0LF_1LF---_1LD1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1899_12 : ~halts (TM_from_str "1RB0LG_1RC1LA_0LD0RG_0RF1RE_0LF---_1LG1RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_0RD0LG_0LF1LE_0RF---_1RG1LD_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1899_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RA1RA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1899_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_1RC---_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1899_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_0LA0LF_0RG---_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1899_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RG1LE_---0LF_1LD1RG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0LF0LF_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RD_1LF1LC_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1LE1RF_1RF1LA_---1RD_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1899_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0LF_1LA1LE_0RC0RE_1RE1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1899_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_0RF1LE_1RD0LA_0LD1RF_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_1RB1RD_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1899_23 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LA_1RF1LE_1LD0LC_0RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1899_24 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0LD_1RE0LF_1RA1LE_1LG1LD_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
