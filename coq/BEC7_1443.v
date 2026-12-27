(* BEC7_1443.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1443) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1443_00 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1LE0RA_1RF1RA_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1LD1RC_1RE0LA_1LF1LA_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1443_01 : ~halts (TM_from_str "1RB1RE_0LC---_0RA1LD_1LC0LD_1RA0RF_1RE1RG_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0LA1RD_1RC0RD_1LA0LF_1LE1LG_1LC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1443_02 : ~halts (TM_from_str "1RB1RE_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_1RC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1443_03 : ~halts (TM_from_str "1RB1RE_0RC---_0LC1LD_1RA1RG_0RF1LE_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RC1RD_1LA1LG_0LF1RE_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1443_04 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LC0LD_1LA0LA_1LE1LF_1LG1LD_1RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1443_05 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LC0RG_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RC0LG_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1443_06 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0RE1RG_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0LE1LG_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1443_07 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LA0RD_---1RC_0RF0RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RA0LD_---1LC_0LF0LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1443_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1LB1RD_0RF1RC_0RG---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1RB1LD_0LF1LC_0LG---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1443_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF0RG_1RE1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF0LG_1LE1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1443_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_0LD1RF_1LC---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_0RD1LF_1RC---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1443_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_0RE1RB_1LF---_1RA0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_0LE1LB_1RF---_1LA0LG_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1443_12 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1RE_0RF1LC_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1LE_0LF1RC_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1443_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC1LA_0RF1RB_1LC0RE_0RG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC1RA_0LF1LB_1RC0LE_0LG1LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1443_14 : ~halts (TM_from_str "1RB1RE_1RC0LA_1RD---_1LE1RC_0RG0LF_0LD0LE_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RA_1LD---_1RE1LC_0LG0RF_0RD0RE_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1443_15 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0RB_0RF0LE_0LD1LC_---1RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD0LB_0LF0RE_0RD1RC_---1LG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1443_16 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1LB_1LA1RD_1LF0RE_0LF0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1RB_1RA1LD_1RF0LE_0RF0RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1443_17 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_1LE0LD_1RA0RC_0RG1LF_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RD1LC_1RE0RD_1LA0LC_0LG1RF_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1443_18 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RA1LD_0RD1LE_1RA0LG_1RB1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1443_19 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1RC0RF_1RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1LC0LF_1LG0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1443_20 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE1LF_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE1RF_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1443_21 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RD_1LE1RA_1RB0LE_---0LG_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LD_1RE1LA_1LB0RE_---0RG_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1443_22 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE0RG_0LE0LA_1LE0RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE0LG_0RE0RA_1RE0LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1443_23 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0RG_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0LG_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1443_24 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1LG_1RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1RG_1LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
