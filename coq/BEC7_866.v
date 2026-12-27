(* BEC7_866.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 866) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_866_00 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LB_0RB0RD_0LF1RE_---0LG_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_866_01 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0RG_1LE1RD_0LF0LE_0RA1LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0LG_1RE1LD_0RF0RE_0LA1RE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_866_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1RC_1LD0LE_---0RG_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1LC_1RD0RE_---0LG_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_866_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RE1LC_1LF1LA_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_866_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_1RC1RD_0LG1LC_1LA1RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_1LC1LD_0RG1RC_1RA1LA_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_866_05 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RC_1LE0RE_0LB1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LC_1RE0LE_0RB1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G A [0;1] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_866_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD1LF_1LE1LG_0LA1LD_0RA0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0LD1RF_1RE1RG_0RA1RD_0LA0LB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_866_07 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_0RA1LD_0LF0LG_1LA0LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_866_08 : ~halts (TM_from_str "1RB0LE_1RC1LB_0LD0RC_1RB1RE_1LF0LA_1LD0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_866_09 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD0RC_1LE0LA_0LF0LG_1RE1LA_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_866_10 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD0RC_0RB1LA_0LF1LG_0LC---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_866_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_0LD0LA_0RF1LA_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LC_0RD0RA_0LF1RA_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D A [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_866_12 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD---_1LD1RA_0LA1LF_1LA0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD---_1RD1LA_0RA1RF_1RA0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_866_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RF_1LA0RC_0LA1LD_1LC1RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LF_1RA0LC_0RA1RD_1RC1LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_866_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LF0LD_1LE1LE_0LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_866_15 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RF1LD_1LE1LE_1LC---_1LA1LF_0RB1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_866_16 : ~halts (TM_from_str "1RB0LF_0LC1LC_1RD1LC_1RE0RD_1LA0LG_1LE---_0LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_866_17 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RF0LD_0LE1LA_1LC1LE_---1RG_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_866_18 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LG_0LE0RD_0LA1RE_1RG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_866_19 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RG_1LE1RD_0LF0LE_1RA0RC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LG_1RE1LD_0RF0RE_1LA0LC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_866_20 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD0LB_1RE1LD_0LA0RE_1LC1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_866_21 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0RC_0LE1LD_1RF1LG_1RC0LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=0001 *)
Lemma bec7_866_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF0LD_1LA1LD_0RB0RD_0LA1RG_1LE---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_866_23 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF1RD_0RC1RE_1RD1RB_0LA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF1LD_0LC1LE_1LD1LB_0RA1RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_866_24 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD1LC_1LF1LA_---1RA_1RG1LD_0RD0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
