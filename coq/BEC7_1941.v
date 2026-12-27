(* BEC7_1941.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1941) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1941_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_1LB---_1RF0LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1941_01 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RA0LB_0LE0RB_1RF0LD_0RF1RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_1941_02 : ~halts (TM_from_str "1RB0LB_1RC1LF_0LD0RC_0LG1LE_---1LA_1LB0LG_1RA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat F C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1941_03 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RC_0LE0RG_1LF1LE_1RG0LB_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1941_04 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA1LF_0RB1RA_0LG---_1LC1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1941_05 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LA1LD_1LA1LF_0RB1RA_0LG---_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1941_06 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RF_0LB0RF_1RD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LF_0RB0LF_1LD1LG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1941_07 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RG_1LE0RA_1RF0LE_0RC---_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LG_1RE0LA_1LF0RE_0LC---_0LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1941_08 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1LC_1LE1LG_1RF1LE_0RB0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1941_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD---_0RB1LD_1LF1LG_0RF1LA_1RF0LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1941_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1RB0LG_0RB1LA_0LA---_1LD0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1941_11 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RE0LD_0RC1LB_1RA1RF_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_0LE0RD_0LC1RB_1LA1LF_1LD1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1941_12 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RG_1LA1LE_0LE0RF_1LD1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LG_1RA1RE_0RE0LF_1RD1RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1941_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LC1RD_0LE0RB_1LA1LE_1LG0RF_1RC---") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1941_14 : ~halts (TM_from_str "1RB0LD_0LC1LE_1LD1RC_1LA0LD_1RC0RF_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RE_1RD1LC_1RA0RD_1LC0LF_1LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1941_15 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LD1LC_0RE1LG_---1LF_1RB0RF_0RG0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1941_16 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LD0LC_1RE0LA_1RG1RF_0RC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RD0RC_1LE0RA_1LG1LF_0LC0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1941_17 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LG1LA_0LE1LD_1RF1LE_0RB0RF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1941_18 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD1RC_0RB0LD_1LA0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD1LC_0LB0RD_1RA0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=11 *)
Lemma bec7_1941_19 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LC_1RE1LE_1RG1LF_0LE0LB_0LA0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat C G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1941_20 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LA0RF_1LF1LE_0LB---_0RC---_1LB1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1941_21 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LA0LD_1RF1RE_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RA0RD_1LF1LE_1LB0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1941_22 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0RA_1RE0RA_1LF1RE_1LC0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD0LA_1LE0LA_1RF1LE_1RC0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1941_23 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RG_---1LC_1LB1RF_0LF0LE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1941_24 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RG_---1LE_1LA0LE_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
