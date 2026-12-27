(* BEC7_785.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 785) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_00 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD1RC_1LE0LD_0RF1RC_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD1LC_1RE0RD_0LF1LC_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_01 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0RD_1LE1RD_---1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1LD0LD_1RE1LD_---1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_02 : ~halts (TM_from_str "1RB0RF_1RC1RC_0RD---_1LD1RE_0LA1RE_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LC_0LD---_1RD1LE_0RA1LE_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_03 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD1RF_0RE1RA_1LC1RE_1LB0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB0RC_1LD1LF_0LE1LA_1RC1LE_1RB0LF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_04 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RC_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_785_05 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RB_0LD1LE_1RE1RF_1RA0RC_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LB_0RD1RE_1LE1LF_1LA0LC_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_785_06 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RD_1LE0RG_1RA0LF_0LE0LB_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LD_1RE0LG_1LA0RF_0RE0RB_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_785_07 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LC0LD_1LA1LE_0LF0RE_0LD---_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_785_08 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RF_1RB0LE_1LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LF_1LB0RE_1RB0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_09 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1RD_1LE0RD_0LE0LC_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF1LD_1RE0LD_0RE0RC_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_785_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RE0LD_0LC1LA_1RA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LE0RD_0RC1RA_1LA0RF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_785_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1LB0LC_0RF---_1LA1RB_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_1RB0RC_0LF---_1RA1LB_1RF0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_785_13 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1LD1RF_0RA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1RD1LF_0LA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_785_14 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE0RF_1LC1LG_1RD---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE0LF_1RC1RG_1LD---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_15 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_1LC---_1RE0RA_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_1RC---_1LE0LA_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_16 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RF_1LE1RD_0RC0LE_1LB0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LF_1RE1LD_0LC0RE_1RB0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_785_17 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RG_1RB1LE_---1LC_1LB1LF_0RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_18 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LA_1LE1RD_0RF0LE_1LD0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RA_1RE1LD_0LF0RE_1RD0LC_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_19 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1LA_1LE1RD_0RF0LE_1LD1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1RA_1RE1LD_0LF0RE_1RD1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_785_20 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA1LE_1RC0LE_0RD0LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA1RE_1LC0RE_0LD0RF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_785_21 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RB_1RF0LE_0LD1LC_1RC1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LB_1LF0RE_0RD1RC_1LC1LA_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_785_22 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RC_1LE0LD_0RB1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LC_1RE0RD_0LB1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_785_23 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE1RG_1LF0RE_0LF1LA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE1LG_1RF0LE_0RF1RA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_785_24 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1LE1RF_1LB0RE_0RG1RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1RE1LF_1RB0LE_0LG1LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
