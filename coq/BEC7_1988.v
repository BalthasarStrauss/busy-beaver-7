(* BEC7_1988.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1988) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1988_00 : ~halts (TM_from_str "1RB0RA_1RC0RC_0LD0RG_1RA1LE_1LD0LF_1LD0LC_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1988_01 : ~halts (TM_from_str "1RB0RA_1RC1RD_0RD---_0LE0RA_1LF0LD_1LG0LE_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1988_02 : ~halts (TM_from_str "1RB0RB_0LC0RA_---1LD_0RE1RB_1RD1LF_1LE0LG_0LF1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1988_03 : ~halts (TM_from_str "1RB0RB_0LC0RA_1LD1LC_1RE1LF_0RA1RB_0LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_04 : ~halts (TM_from_str "1RB0RB_0LC1RB_1RF1RD_1LE0RD_0LE1LC_---1RG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LB_1LF1LD_1RE0LD_0RE1RC_---1LG_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_05 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RC_0LE0LD_1RF1LE_1RG1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_1LG1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_06 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RA0LD_---0LE_1LF1LC_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=3 qL=- d1=100 *)
Lemma bec7_1988_07 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD0RA_1LE0RB_0LF0LC_1RA1LG_0RA---") c0.
Proof. solve_becpos7_vm 1000%N 3%nat E B (@nil Sym) (@nil Sym) [1;1;0] [1;0;0] [1;0;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1988_08 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE0RD_1LB1RD_0LC1RF_1RG1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE0LD_1RB1LD_0RC1LF_1LG1LE_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_09 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_10 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD1RC_1LE0RD_0LE0LF_1RB1LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD1LC_1RE0LD_0RE0RF_1LB1RG_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1988_11 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RB_1LE0LE_0RF0LD_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1LB_1RE0RE_0LF0RD_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1988_12 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RA1LD_1LE0LB_1RF0RE_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_0LA1RD_1RE0RB_1LF0LE_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1988_13 : ~halts (TM_from_str "1RB0RD_1RC0LB_0LA0LD_1LE0RF_1LB1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_0RA0RD_1RE0LF_1RB1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1988_14 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LB_1LF1LG_---0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1988_15 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_16 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1988_17 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RG_0RF1LE_0LD0LE_1RB---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LG_0LF1RE_0RD0RE_1LB---_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1988_18 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LC_1RA0LF_0RA1LA_1LD1LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_19 : ~halts (TM_from_str "1RB0RE_0RC1RG_1RD---_0LA1RD_1LF1RE_1LA0LF_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1LD---_0RA1LD_1RF1LE_1RA0RF_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_1988_20 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LC_1RF1RG_1RC1LG_0LC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1988_21 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LC_1RA0LA_1LF---_1LG0LE_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1988_22 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_0LC1LB_---0LC_1RB0RG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_0RC1RB_---0RC_1LB0LG_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1988_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1RF0LD_1RG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1LF0RD_1LG0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1988_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RG_1RE1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LG_1LE1LD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
