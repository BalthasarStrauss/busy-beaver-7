(* BEC7_1748.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1748) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_00 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_0RE0RF_1RC---_1RG1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_0LE0LF_1LC---_1LG1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_01 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_1LE0RE_0RF1RE_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_1RE0LE_0LF1LE_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1748_02 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_1748_03 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RA0LD_1LE1LG_0LF---_0RB1LB_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_04 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1RC_0LE0LD_1RF1LE_0RA0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1RD1LC_0RE0RD_1LF1RE_0LA0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1748_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1LG0LF_---1LD_1RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1748_06 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1RE1LG_1RF---_0LD0LG_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1748_07 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LE0LD_1LF0LB_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_1748_08 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RG_1LG0LE_1LA1LE_---0RC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD0LG_1RG0RE_1RA1RE_---0LC_0LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;1;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1748_09 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RD_1LB0RE_1RF0RA_1LG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1LD_1RB0LE_1LF0LA_1RG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1748_10 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LA0RG_1LF0RE_0LF0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RA0LG_1RF0LE_0RF0RA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1748_11 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1LB1RD_0RF1RD_0RG---_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1RB1LD_0LF1LD_0LG---_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_12 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF0RG_---0RG_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF0LG_---0LG_1RB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1748_13 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RE1LD_1LC0LD_---1RA_0RG1RF_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_0LE1RD_1RC0RD_---1LA_0LG1LF_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_14 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA0RB_0RF1LB_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA0LB_0LF1RB_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1748_15 : ~halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_0LC1LD_0RG1LF_---1LC_1LE1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1748_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RD1LA_---1RF_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LD1RA_---1LF_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1748_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0RD_1RE0LD_0RB1RA_---1RG_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0LD_1LE0RD_0LB1LA_---1LG_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_18 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RD_1LA1RD_1LF0RE_0LF0LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LD_1RA1LD_1RF0LE_0RF0RG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1748_19 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RC_1LE1RA_0LG0RB_1LD---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_20 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RF_0LD0LA_1LD0RE_1LA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LF_0RD0RA_1RD0LE_1RA1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1748_21 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RC_1LE1LB_0RB1LF_1RD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD1LC_1RE1RB_0LB1RF_1LD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1748_22 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_0LD1LA_1LD0RE_0RC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_0RD1RA_1RD0LE_0LC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1748_23 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD1RC_0LD1LA_1LD0RE_0RC1RG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD1LC_0RD1RA_1RD0LE_0LC1LG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1748_24 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD0RG_1RE---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD0LG_1LE---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
