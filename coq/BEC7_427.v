(* BEC7_427.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 427) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_427_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LD0RC_0RB1LE_0LG0LF_0RE---_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_427_01 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RD_0LG1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LD_0RG1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_427_02 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RG1LD_1RA0LD_1RA0RC_1LF0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LF_1LG1RD_1LA0RD_1LA0LC_1RF0LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_427_03 : ~halts (TM_from_str "1RB1RE_0RC1LB_1LA0RD_0RC1RC_1LF1RE_0LG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RB_1RA0LD_0LC1LC_1RF1LE_0RG0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_427_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF1RF_1RA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF1LF_1LA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_427_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB1RF_1RA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB1LF_1LA1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_427_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_0LC1LF_0RB1RA_---1LC_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LE0RD_0RC1RF_0LB1LA_---1RC_1LB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_427_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RA0RF_0RG1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LA0LF_0LG1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_427_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_427_09 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1LC_0RE0RD_1LF0LC_0LG1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_427_10 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1RC_1LE0LD_0RA0RF_1RG0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1LC_1RE0RD_0LA0LF_1LG0RA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_427_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RG_---1RE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_427_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RC_1LE0LD_0RA1RG_1RA0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LC_1RE0RD_0LA1LG_1LA0LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_427_13 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_427_14 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RC_1LE0LD_0RA0RG_0LB---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD1LC_1RE0RD_0LA0LG_0RB---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_427_15 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_0LB---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_0RB---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_427_16 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0RG_1LE1LB_1LF1LE_1RG0LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_427_17 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1LF_1LC0LA_1RG0RF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LD0RC_1RE1RF_1RC0RA_1LG0LF_0LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat G C (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_427_18 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1RA_1LC1RG_1LA0RE_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LD0RC_1RE1LA_1RC1LG_1RA0LE_1LE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_427_19 : ~halts (TM_from_str "1RB1RF_0LC---_1LF0LD_1LE1LB_0LC0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_427_20 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LC_1LE0RD_0RE1RA_0RA1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0RC_1RE0LD_0LE1LA_0LA1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_427_21 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE0LA_0RD0LE_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE0RA_0LD0RE_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_427_22 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0RF_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0LF_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_427_23 : ~halts (TM_from_str "1RB1RF_1LC---_0LF0LD_1LE1LE_1LC0LE_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_427_24 : ~halts (TM_from_str "1RB1RF_1LC---_1RA1RD_1LE0RD_0LE1LC_0RG1RB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA1LD_1RE0LD_0RE1RC_0LG1LB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
