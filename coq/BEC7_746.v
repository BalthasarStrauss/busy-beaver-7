(* BEC7_746.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 746) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_746_00 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_1RG1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_1LG1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_746_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC0LF_1RA---_1RF0RG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE0RD_0RC0RF_1LA---_1LF0LG_0RE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_746_02 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LF1LD_1LE1LC_1LC0LG_1RA1LA_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_746_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD1RC_0RB0LD_1LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_746_04 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0RB_1RF0LE_0LD1LC_0RG1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD0LB_1LF0RE_0RD1RC_0LG1LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_746_05 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD0RC_0LD1LE_0LF0LA_1LB0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_746_06 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RG_0LE0LD_1RE0RB_0LA1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1LG_0RE0RD_1LE0LB_0RA1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_746_07 : ~halts (TM_from_str "1RB0RD_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RG---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LG---_0RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_746_08 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0RE_1RE0LB_1LF0RD_1RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0LE_1LE0RB_1RF0LD_1LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_746_09 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RE_1LF0LE_0RF1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LE_1RF0RE_0LF1LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_746_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RA1LB_1LE1LD_1RF0RE_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0LA1RB_1RE1RD_1LF0LE_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_746_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0LB_1RE1RB_1RC1LF_0LC0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_746_12 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE1RD_0RC1RD_0LF0RG_0RA0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE1LD_0LC1LD_0RF0LG_0LA0RE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_746_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0RD_1RE0LD_0RB1RE_---1RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_746_14 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1RA_1RC1RE_---1LF_1LG0LF_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD1LA_1LC1LE_---1RF_1RG0RF_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_746_15 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LA1RF_1LE1RD_1LB0LE_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RA1LF_1RE1LD_1RB0RE_0LG---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_746_16 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE---_1LF0RF_1LA0LG_1LE1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_746_17 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LD_0LF1RA_---1LG_1LA0LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_746_18 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA1LE_1RC0LE_1RG0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA1RE_1LC0RE_1LG0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_746_19 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RA_1LB0RE_0RA0LF_1LG---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0LA_1RB0LE_0LA0RF_1RG---_1RD0RG")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A G (@nil Sym) (@nil Sym) [0;1;0] [0;0;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_746_20 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1RF_0RA1LE_0LD0LE_0RA0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD1LF_0LA1RE_0RD0RE_0LA0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_746_21 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RD1LB_0RA---_0RF1RF_1RG1RE_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_1LD1RB_0LA---_0LF1LF_1LG1LE_1RC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_746_22 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LF1LD_1LE---_0LF0RA_1LA0LG_1LC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_746_23 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RC_1LA0LE_---1LC_0RG0RF_1LG0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_746_24 : ~halts (TM_from_str "1RB0RE_1LC---_0RA1LD_1LC0LD_0LA1LF_1RG0RF_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LA1RD_1RC0RD_0RA1RF_1LG0LF_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.
