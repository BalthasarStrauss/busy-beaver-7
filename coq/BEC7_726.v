(* BEC7_726.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 726) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_726_00 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1RA_1LE1LC_1LB1RE_0RA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_0RD1LA_1RE1RC_1RB1LE_0LA0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_726_01 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1LG_1LE---_1RF0LB_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_726_02 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RC_1LE0RD_1RB0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LC_1RE0LD_1LB0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_726_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_0LE0RE_---1LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_0RE0LE_---1RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_726_04 : ~halts (TM_from_str "1RB0RF_1LC---_0LC0LD_1RE1RG_1RA1LF_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RC0RD_1LE1LG_1LA1RF_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_726_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0LC1LB_1LF---_0LG0RB_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0RC1RB_1RF---_0RG0LB_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_726_06 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RA0RD_0RF1LE_0LB---_1RG0LB_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_726_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LB0LD_1LA---_0RB0RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RB0RD_1RA---_0LB0LG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_726_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE0LB_0RF---_1RG1LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE0RB_0LF---_1LG1RF_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_726_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE1LG_1RD0RF_1RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE1RG_1LD0LF_1LA---_0LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_726_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_1RE1RB_0RF---_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_1LE1LB_0LF---_1LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_726_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RA0LD_1RG1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LA0RD_1LG1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_726_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RD_---1RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LD_---1LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_726_13 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1RG_1LE0RC_1RA0LF_0LE1LD_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD1LG_1RE0LC_1LA0RF_0RE1RD_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_726_14 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD---_1LE0RD_0LE0LF_1LF1LG_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LB_0LD---_1RE0LD_0RE0RF_1RF1RG_1LA1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_726_15 : ~halts (TM_from_str "1RB0RF_1RC1LB_0LD0RC_0RB1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_726_16 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_0LF0LE_0RG1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_0RF0RE_0LG1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_726_17 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RC_1LA0LD_0RA1RB_0RG0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LC_1RA0RD_0LA1LB_0LG0RC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_726_18 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD0RG_1LE---_0LA0LE_1LE1RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD0LG_1RE---_0RA0RE_1RE1LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_726_19 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LD1RC_1LE0LD_0RE1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RC_1RD1LC_1RE0RD_0LE1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_726_20 : ~halts (TM_from_str "1RB0RG_0RC1RA_0RD0RF_1LE0RD_0LE1LA_1LE---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0LD0LF_1RE0LD_0RE1RA_1RE---_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_726_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC1LB_0RB1RF_1RB1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC1RB_0LB1LF_1LB1LE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_726_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_0RE0LB_1RF---_1LB0RD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_0LE0RB_1LF---_1RB0LD_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_726_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LF_0RF1LE_1RB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE1RF_0LF1RE_1LB0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_726_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0RB_1RF1RA_0RA0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0LB_1LF1LA_0LA0RF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
