(* BEC7_543.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 543) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_543_00 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD1RB_0LE---_1LG1LF_1LE0LF_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD1LB_0RE---_1RG1RF_1RE0RF_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_01 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RC_0LD1LE_1RA1LE_1LF1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LC_0RD1RE_1LA1RE_1RF1LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_543_02 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB1RD_0LF0RA_---1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB1LD_0RF0LA_---1LG_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_543_03 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0LE1RG_0LA0LE_1LE1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0RE1LG_0RA0RE_1RE1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_04 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE---_1RC0LE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE---_1LC0RE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_543_05 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD---_1LE0LB_1RA0LD_0RA1RE_0LD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_543_06 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LD0RF_0RE0LD_1LF1RB_1LD1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_0RD0LF_0LE0RD_1RF1LB_1RD1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_543_07 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_0RE1RA_---1LF_1LG0RG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_0LE1LA_---1RF_1RG0LG_1LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_543_08 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0RC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0LC0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_09 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LB0RE_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RB0LE_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_10 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE0LA_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE0RA_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_543_11 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD---_1LE0LB_1RA0LD_0RA1RE_1LG1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_543_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LE0LD_0RB0LC_1RA0LC_0RA1RE_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_13 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1RB_1RA0RG_1LD1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1LB_1LA0LG_1RD1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_543_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LA1LB_0RB1RA_0RG1LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_543_15 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD1RC_1LE0LD_0RA1LC_1LA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD1LC_1RE0RD_0LA1RC_1RA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_543_16 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_1LD0RA_1RG---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_1RD0LA_1LG---_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_17 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RG_0RA1RE_1RA---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LG_0LA1LE_1LA---_0RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_543_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1LE1RG_0RA0LD_1RA1RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1RE1LG_0LA0RD_1LA1LE_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_543_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LD0RA_---1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RD0LA_---1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_543_20 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD1LC_1RE0LC_1RA---_1RE0RB_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD1RC_1LE0RC_1LA---_1LE0LB_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_21 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0RE_1RE1RD_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0RD0LE_1LE1LD_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_543_22 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_1LE0LD_0RF1LC_1RA0RG_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LC_1RE0RD_0LF1RC_1LA0LG_1RF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_543_23 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RD_1LE1RD_---0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LD_1RE1LD_---0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_543_24 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_0RG1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_0LG1LD_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
