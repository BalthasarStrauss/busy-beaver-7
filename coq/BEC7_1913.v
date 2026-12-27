(* BEC7_1913.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1913) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1913_00 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LA0LD_1LE0LG_---0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1913_01 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LE0LG_1RF0LB_1RC1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1913_02 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LE_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RE_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1913_03 : ~halts (TM_from_str "1RB1RE_0LC---_0LE1LD_1LE0RG_1RF0LC_0LF1RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RE1RD_1RE0LG_1LF0RC_0RF1LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1913_04 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1LE0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1913_05 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LC_1LE0RD_0RG1RF_1LC1RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RC_1RE0LD_0LG1LF_1RC1LF_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1913_06 : ~halts (TM_from_str "1RB1RE_0RC0RB_1RD0LG_1LA---_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1LD0RG_1RA---_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1913_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LA1RG_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RA1LG_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1913_08 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0RE0RG_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0LE0LG_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1913_09 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LB1RD_0RE---_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RB1LD_0LE---_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1913_10 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RC_0LE0LD_0RA0LF_1RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD1LC_0RE0RD_0LA0RF_1LA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_1913_11 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1LD_1LC0LD_0RC1RF_1RG0RF_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0LA1RD_1RC0RD_0LC1LF_1LG0LF_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1913_12 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RE0RG_0LD1RF_0RA1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LE0LG_0RD1LF_0LA1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1913_13 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_0LF0RE_1RC0RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RF1LD_0RF0LE_1LC0LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1913_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RG1LD_1RA0LF_1LD0RE_0LB1LC_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1913_15 : ~halts (TM_from_str "1RB1RE_1LC0LA_---1LD_1RB0LD_0RF1RA_0RA1RG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RA_---1RD_1LB0RD_0LF1LA_0LA1LG_1RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1913_16 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1LB1RD_0RF---_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1RB1LD_0LF---_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1913_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_0LC1LB_1RB1RF_0RG---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_0RC1RB_1LB1LF_0LG---_1LC0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1913_18 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RB_0RF1RA_0LD1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LB_0LF1LA_0RD1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1913_19 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LF1LA_---1RA_1RC0RE_0RB0LG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RF1RA_---1LA_1LC0LE_0LB0RG_0RF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G F [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1913_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_---1LD_0LE0LD_0RA1RA_0RA1RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_---1RD_0RE0RD_0LA1LA_0LA1LG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1913_21 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RE0LD_0LC1LB_1RF1LG_1RB1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_0LE0RD_0RC1RB_1LF1RG_1LB1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1913_22 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_1RC0RF_0RB---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_1LC0LF_0LB---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1913_23 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RC1LD_1RB0LB_1LF---_1RC0LG_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1913_24 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LE_0LF1LD_1RD1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RE_0RF1RD_1LD1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
