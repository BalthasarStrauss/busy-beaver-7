(* BEC7_1808.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1808) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1808_00 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF0RG_0LE1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF0LG_0RE1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1808_01 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LG_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RG_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1808_02 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_0LD1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_0RD1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1808_03 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LE0LD_0RB0RD_1LF---_1LA0LC_1RD1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1808_04 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LD0LB_1RE1LD_1RF0RE_0LF0LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1808_05 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0RF_0LD1LE_1RE1RA_0RC1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0LF_0RD1RE_1LE1LA_0LC1RB_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_1808_06 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_1RG1RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_1LG1LD_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1808_07 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1RA_1LE0RC_0RF1LG_1RC1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RE1LA_1RE0LC_0LF1RG_1LC1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1808_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD1LC_0LE1LG_1LA0LG_0RB0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1808_09 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LF0LD_1RE0RG_1LF1RE_0RB0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1RF0RD_1LE0LG_1RF1LE_0LB0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1808_10 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LA0RC_1RE1LF_1LF---_1LG1RG_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1808_11 : ~halts (TM_from_str "1RB0RE_0LC1LA_1LD1RC_0RB0LD_0RF1RE_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RA_1RD1LC_0LB0RD_0LF1LE_1LC0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1808_12 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LA1LC_1LC0RD_1RC0LF_1LG0LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1808_13 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RC0RF_0RG0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_0LG0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1808_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RE1LD_0LC1RF_0RA0LF_1LC1LG_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1808_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LE1RF_1LC0RG_0RA1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RE1LF_1RC0LG_0LA1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1808_16 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LG_0RF---_0LD0RF_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RG_0LF---_0RD0LF_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1808_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RE_1RF0LB_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LE_1LF0RB_1LA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1808_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1RG_1RA1LF_---0RD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1LG_1LA1RF_---0LD_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1808_19 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_0RE0LC_1RA1RF_0RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_0LE0RC_1LA1LF_0LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1808_20 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_1RE---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LG_1LE---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_1808_21 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0RE_0LG0LE_0RA1LF_1LC---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat G E B [0;0] [1;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1808_22 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD0RF_0LA0LD_1LD1RE_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1LD0LF_0RA0RD_1RD1LE_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1808_23 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD0LB_1LA---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD0RB_1RA---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1808_24 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0RB_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RB0LB_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
