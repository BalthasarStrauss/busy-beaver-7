(* BEC7_028.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 28) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_028_00 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0RA_1LE1RG_0LF0LE_0RA1LD_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0LD0LA_1RE1LG_0RF0RE_0LA1RD_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_028_01 : ~halts (TM_from_str "1RB---_0LC0RB_0RA1RD_1RE0LG_0LF1LG_0RB0LE_1LE0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_028_02 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0LD_1RA0RC_1LE1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0RD_1LA0LC_1RE1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_028_03 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0LE0RE_1RF1RC_1RG0RD_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RB_0RE0LE_1LF1LC_1LG0LD_0LA1LF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_028_04 : ~halts (TM_from_str "1RB---_1LC1LD_0LG1LA_1RE0LD_0RE0RF_1LB1LA_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_028_05 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_1RA0RF_1LB0RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_1LA0LF_1RB0LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_028_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1RD1LB_1RB1RF_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1LD1RB_1LB1LF_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_028_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1LE1RD_1RF0LE_0LF0RA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1RE1LD_1LF0RE_0RF0LA_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_028_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1LB1LD_1LB0RE_1LA1LG_1LD1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_028_09 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1LE0RD_0LE0LF_0RA1LG_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LB_1RE0LD_0RE0RF_0LA1RG_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_028_10 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RF_1LE0RD_0LE0LF_1LG1LB_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_0LD0LF_1RE0LD_0RE0RF_1RG1RB_1RF1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_028_11 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_1LC1LA_1RG0RD_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_1RC1RA_1LG0LD_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_028_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_---1RF_1RB0RD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_---1LF_1LB0LD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_028_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA1LB_0RF1RE_1RG0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA1RB_0LF1LE_1LG0LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_028_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LE_0RG1RF_0LF0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RE_0LG1LF_0RF0LD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_028_15 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD---_1LE0LF_1LA0LF_0RF1LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD---_1RE0RF_1RA0RF_0LF1RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_028_16 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1LA0LF_1RB0RE_1LG0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_028_17 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RC_0LD1LE_1RF0RA_0LD1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD0LC_0RD1RE_1LF0LA_0RD1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_028_18 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LF1LD_1RE0LG_0RE0RC_1LA---_0LD1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_028_19 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0RD_1LB1RE_1LF1RG_0RB1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0LD_1RB1LE_1RF1LG_0LB1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_028_20 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LF_0LC0RE_1RG0RD_1LA1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_028_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LA0LD_1RF0LE_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RA0RD_1LF0RE_1LB0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_028_22 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RD1LC_1LE1LA_1LF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_028_23 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RC_0RA0RE_1LF1LG_0LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_028_24 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LB_0RE1LB_1LG1RF_0RB0LE_0LA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.
