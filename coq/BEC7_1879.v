(* BEC7_1879.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1879) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1879_00 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LG1LD_0LE0LG_1LF0RB_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1879_01 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LD1LB_1LE0RB_1RA1LF_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1879_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LA1RD_---1LE_1LB0LE_1RB0RG_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_1RA1LD_---1RE_1RB0RE_1LB0LG_0RC0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1879_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LB_1LE0LE_1LF0LD_1RG1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1879_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LE1LD_0LB1LC_1RF0LF_1RA0LF_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1879_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LE1LD_1RC0LB_1LF---_1RA1LF_0LD0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1879_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE---_1LB0LG_1RA1LF_0RD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_1879_07 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD1RA_1LE0LD_1LB1LF_---0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD1LA_1RE0RD_1RB1RF_---0RG_0RB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [0] [1] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1879_08 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_0LB1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1879_09 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1879_10 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_1LC1RD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_1RC1LD_1RB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1879_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0LC_1LE---_1LF0LE_0RA0RB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0RC_1RE---_1RF0RE_0LA0LB_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1879_12 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD1RF_0LE1LD_1RA0LD_0RD1LG_---0LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1879_13 : ~halts (TM_from_str "1RB0RB_1RC1RB_0RD1RG_0LD1LE_---0LF_1RA1LF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_0LD1LG_0RD1RE_---0RF_1LA1RF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1879_14 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RD1RC_1LE1RD_0LF0LE_1RA1LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_0LD1LC_1RE1LD_0RF0RE_1LA1RF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1879_15 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1RC_0LE0LD_1RA0RC_---1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1LC_0RE0RD_1LA0LC_---1LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1879_16 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LC0LC_1LG1RF_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RC0RC_1RG1LF_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1879_17 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RF0LD_1RA0LE_0RC0LD_1LA1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LF0RD_1LA0RE_0LC0RD_1RA1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1879_18 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RC_1RB1LE_0RA0LF_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1879_19 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LG0RA_1RE---_1LF1RE_0LC0LF_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_0RG0LA_1LE---_1RF1LE_0RC0RF_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1879_20 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1RC_0RB0LD_0RB0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1LC_0LB0RD_0LB0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1879_21 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LD_0LF0LG_1RA1LD_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1879_22 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1RA_0LF0LE_1LC0LE_0RG0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1LA_0RF0RE_1RC0RE_0LG0LC_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1879_23 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1RF_0RA1LE_0LD0LE_1LC0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1LF_0LA1RE_0RD0RE_1RC0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1879_24 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE0RD_1LB1RG_1RA0RF_1RG1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE0LD_1RB1LG_1LA0LF_1LG1RC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
