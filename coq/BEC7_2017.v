(* BEC7_2017.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2017) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2017_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1RG1LB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2017_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LE_1RG1LC_1LA0RE_1LF0LC_0RF0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat C G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2017_02 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LC_0RE0RD_0LF1LC_1LE1LA_1RG1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2017_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LE0LD_0RF0LG_1RE1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RE0RD_0LF0RG_1LE1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2017_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RC1RE_1LF1RE_0LD0LF_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LC1LE_1RF1LE_0RD0RF_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2017_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_0RF0LE_0LD1RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_0LF0RE_0RD1LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2017_06 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RB_1LE0RD_0LE0LF_0RB0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LB_1RE0LD_0RE0RF_0LB0RG_1RF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2017_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RG0LE_1LC0RA_0LE0LA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2017_08 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0RB_1RE1LC_1LF0LA_1LG0LE_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2017_09 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RC_1LE1RE_1LF1RG_0RD0LF_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LC_1RE1LE_1RF1LG_0LD0RF_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2017_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_0RC0LE_0LD0RB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_0LC0RE_0RD0LB_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2017_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0LE_1RA1LC_1RF1LG_0RC0RF_1LE1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2017_12 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RE_1LA0LG_1LF1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2017_13 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_1LA1LB_0RC1RF_1RC0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2017_14 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1RC0LG_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2017_15 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RF1LA_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LF1RA_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2017_16 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1RC0RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1LC0LG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=001 *)
Lemma bec7_2017_17 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RA_0LE0LD_1RF1LG_0LE1RF_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LA_0RE0RD_1LF1RG_0RE1LF_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_2017_18 : ~halts (TM_from_str "1RB0LA_0LC1RF_0RD1RC_1LE1RB_1LA0RG_1LC0RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_0LD1LC_1RE1LB_1RA0LG_1RC0LE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_2017_19 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RE_1RD1RF_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LE_1LD1LF_1LG0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=01 *)
Lemma bec7_2017_20 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_1RD1RF_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_1LD1LF_1LG0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2017_21 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA1RC_0LE0LD_0RF1RC_0RG1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA1LC_0RE0RD_0LF1LC_0LG1LB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2017_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1RE0RA_1LE1LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_1LE0LA_1RE1RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2017_23 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1LA1RD_---0RF_1RG0RE_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1RA1LD_---0LF_1LG0LE_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2017_24 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_1RB1RF_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_1LB1LF_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
