(* BEC7_301.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 301) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_301_00 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD0RC_0LD0LE_1RF1LE_1RG0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD0LC_0RD0RE_1LF1RE_1LG0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_301_01 : ~halts (TM_from_str "1RB1RA_1LC---_1RF0RD_1LE1RD_0LF0LE_1RG1LF_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1LF0LD_1RE1LD_0RF0RE_1LG1RF_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_301_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_0LA1RF_0RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_0RA1LF_0LG0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_301_03 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LD1RF_1RG0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RD1LF_1LG0LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_301_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA0RF_0RG1RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA0LF_0LG1LA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_301_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA0LG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0RG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_301_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RG0RF_1RG---_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LG0LF_1LG---_1LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=0 d1=11 *)
Lemma bec7_301_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0LE0LD_0RA0LA_0RA1RG_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0RE0RD_0LA0RA_0LA1LG_0LA0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_301_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RE1LD_0LC0LD_1RA1RF_0RG0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LE1RD_0RC0RD_1LA1LF_0LG0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_301_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LC1LD_0RE0LD_0LF1RA_1RC---_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_1RC1RD_0LE0RD_0RF1LA_1LC---_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_301_10 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RE1LD_0LB0LD_---0RA_0RF0RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_0LE1RD_0RB0RD_---0LA_0LF0LG_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_301_11 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LE0RD_0RA1LC_0LD0LE_---1RG_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_1RE0LD_0LA1RC_0RD0RE_---1LG_0LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E D [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_301_12 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_301_13 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RE_1LE0RD_0LE0LF_1RG1LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LE_1RE0LD_0RE0RF_1LG1RF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_301_14 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD---_1LE0RD_0LE0LF_0RA0LG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD---_1RE0LD_0RE0RF_0LA0RG_1RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_301_15 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD1LE_1RG0LC_0LF1LD_1LB---_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_301_16 : ~halts (TM_from_str "1RB1RB_1RC0LB_0LD0RC_0RA1LE_1LF1LA_1RG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_301_17 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LE_1LF1LE_0LC---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_301_18 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1RD_0RC1RA_0LF0LG_0LG0LE_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1RE1LD_0LC1LA_0RF0RG_0RG0RE_1LG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_301_19 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LD0LD_0RE0LC_0RF0RG_1RE1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_1RD0RD_0LE0RC_0LF0LG_1LE1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_301_20 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1RG_0RE---_1LE1RF_1LB1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1LG_0LE---_1RE1LF_1RB1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_301_21 : ~halts (TM_from_str "1RB1RD_1LC---_0LG0RA_0RE1RA_1RF0LC_1RC0RC_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0RG0LA_0LE1LA_1LF0RC_1LC0LC_0LE1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_301_22 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0LD_0RE0RF_1LB1RE_---0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0RD_0LE0LF_1RB1LE_---0LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_301_23 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1RC_0RE0LD_1LF0RA_0LB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1LC_0LE0RD_1RF0LA_0RB1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_301_24 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_1RE1LD_1RF0RG_1LA---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_1LE1RD_1LF0LG_1RA---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
