(* BEC7_151.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 151) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_151_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1LA1RF_0RA0RD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1RA1LF_0LA0LD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_151_01 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1RF1RA_0RA1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1LF1LA_0LA1RC_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_151_02 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE1LE_1RF0RB_0RA1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE1RE_1LF0LB_0LA1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_151_03 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE1RB_1LF0RA_1LD0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE1LB_1RF0LA_1RD0LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_151_04 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0LE0RC_0RF1LD_1RA1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0RE0LC_0LF1RD_1LA1LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_151_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE0LC_0RA1RF_0LG---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE0RC_0LA1LF_0RG---_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_151_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RG_---1RF_0RA---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LG_---1LF_0LA---_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_151_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_1RE0RF_0RA0LD_1RE0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_1LE0LF_0LA0RD_1LE0RA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_151_08 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LC_0LE1RF_0RD1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1LD0RC_0RE1LF_0LD1RE_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_151_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LC1LD_1LA---_0RA0RF_0RE1LD_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0RC1RD_1RA---_0LA0LF_0LE1RD_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_151_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RF_1LE1RD_0RC0LE_1RE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD1LF_1RE1LD_0LC0RE_1LE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_151_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RC_0RE0LD_0LC1RF_0RA1LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LC_0LE0RD_0RC1LF_0LA1RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_151_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_1LE1RD_0RC0LE_0RF1LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_1RE1LD_0LC0RE_0LF1RA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_151_13 : ~halts (TM_from_str "1RB0RG_1RC0RD_0RD1RE_1LE1RA_0LF0LB_1RD0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_0LD1LE_1RE1LA_0RF0RB_1LD0RF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A F (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_151_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RC_0RE0LD_0LC1LA_1RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LC_0LE0RD_0RC1RA_1LA0RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_151_15 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RF_1LE1RD_1LA0LE_1RA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD0LF_1RE1LD_1RA0RE_1LA---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_151_16 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_0RF1LE_1RC0LE_0RC1RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_0LF1RE_1LC0RE_0LC1LA_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_151_17 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD1RF_0RA1LE_0LD0LE_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD1LF_0LA1RE_0RD0RE_0LA0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_151_18 : ~halts (TM_from_str "1RB0RG_1RC1RC_0RD0LE_1RE---_1LF1RD_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LC_0LD0RE_1LE---_1RF1LD_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_151_19 : ~halts (TM_from_str "1RB0RG_1RC1RG_1RD---_0RE0LD_1LF1RA_1LD1RF_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_1LD---_0LE0RD_1RF1LA_1RD1LF_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_151_20 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1LE1RF_1LF1RG_---1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1RE1LF_1RF1LG_---1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_151_21 : ~halts (TM_from_str "1RB1LA_0LB1RC_0LA0RD_1RE1RG_0RF1RG_1LB0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_0RA0LD_1LE1LG_0LF1LG_1RB0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_151_22 : ~halts (TM_from_str "1RB1LA_0LB1RC_1LA1RD_1RE0RG_0RF---_0RG0LD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1RA1LD_1LE0LG_0LF---_0LG0RD_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_151_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RA1RE_1LF---_1LG0LF_1LD0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_151_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE0LF_1LD1LG_1LD0LE_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.
