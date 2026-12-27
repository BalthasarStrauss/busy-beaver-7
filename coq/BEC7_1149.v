(* BEC7_1149.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1149) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=01 *)
Lemma bec7_1149_00 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RF1LA_0RE---_0LF1RE_1RG0RC_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LF1RA_0LE---_0RF1LE_1LG0LC_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1149_01 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1LF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1149_02 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LC1LD_0RA0LE_---1LB_1LA1RG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RC1RD_0LA0RE_---1RB_1RA1LG_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1149_03 : ~halts (TM_from_str "1RB0LA_0RC1LE_0RD0RF_1LA1RD_0LB1LE_---1RG_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_0LD0LF_1RA1LD_0RB1RE_---1LG_0LD0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1149_04 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD---_1LE0RF_1LA0LF_0RF1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD---_1RE0LF_1RA0RF_0LF1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1149_05 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD0RE_1LA1RD_---0RF_1LC1RE_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD0LE_1RA1LD_---0LF_1RC1LE_1LB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_06 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1LG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1RG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RE_0RE0RA_1LF1RG_1LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LE_0LE0LA_1RF1LG_1RA---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1LG0RD_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_1RG0LD_0LF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RE_1RB1RF_1LG0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LE_1LB1LF_1RG0LD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LG0RD_---1LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RG0LD_---1RE_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_11 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1LB1RF_0LC0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1RB1LF_0RC0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1149_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RB1RG_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB1LG_0RD0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1149_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LA1LA_0RF1RE_1LF0RG_0RC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RA1RA_0LF1LE_1RF0LG_0LC1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1149_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_0RB1RE_1LF0RC_1RB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_0LB1LE_1RF0LC_1LB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1149_15 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LD0LB_1RE1LD_1RF0RE_0LA0RE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1149_16 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RC_0LE0RE_1RD0LF_0RA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_17 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0RC_0LE1RB_0LF---_1LC1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1149_18 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LE1LD_1LA1RD_1LF---_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1149_19 : ~halts (TM_from_str "1RB0LB_0RC1RA_1LD1RF_1LE0RE_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LA_1RD1LF_1RE0LE_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1149_20 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD1LA_1RE0LD_0RE0RF_0LG1RF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=001 *)
Lemma bec7_1149_21 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RA_1LE0LD_0RF1LC_1RC1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LA_1RE0RD_0LF1RC_1LC1LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1149_22 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0LF_0RG1LE_1RC0LE_---1RD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0RF_0LG1RE_1LC0RE_---1LD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1149_23 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD0RE_0RF1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD0LE_0LF1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1149_24 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1LG_0RE1RA_1LC1LF_0RB---_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.
