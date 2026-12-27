(* BEC7_1038.v — 18 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1038) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1038_00 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1LE0RC_0RF0RC_0RA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1RE0LC_0LF0LC_0LA1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1038_01 : ~halts (TM_from_str "1RB1RF_1RC0RB_1LD1RB_1LE0LD_0RA1LD_1RG---_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LB_1RD1LB_1RE0RD_0LA1RD_1LG---_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1038_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RC_0LD0LE_0RA1LF_1LE0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LC_0RD0RE_0LA1RF_1RE0LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1038_03 : ~halts (TM_from_str "1RB1RF_1RC1RE_0RD1RF_1LA---_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0LD1LF_1RA---_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1038_04 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0LC_1LE1RF_1LC1RE_---0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD0RC_1RE1LF_1RC1LE_---0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1038_05 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1LF0RE_0RG1RC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1RF0LE_0LG1LC_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1038_06 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_0RE1LB_0LB1RF_1RC0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_0LE1RB_0RB1LF_1LC0LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1038_07 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LA---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1038_08 : ~halts (TM_from_str "1RB1RG_1LB1RC_0RF0RD_1LE---_0LE1LA_1LE1RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1LC_0LF0LD_1RE---_0RE1RA_1RE1LF_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1038_09 : ~halts (TM_from_str "1RB1RG_1LC---_0LF0RD_1LE1RD_0LF0LE_1RF0RG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RF0LD_1RE1LD_0RF0RE_1LF0LG_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1038_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC1LB_1RD---_1RB1RA_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC1RB_1LD---_1LB1LA_1LF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1038_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LD_1RA1LF_1RB1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RD_1LA1RF_1LB1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1038_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG1LD_1LE0LE_0RF0LD_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LG1RD_1RE0RE_0LF0RD_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1038_13 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_1RF0RB_1LE0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB1LE_1LF0LB_1RE0LC_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1038_14 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1LD_1RF1LC_0LE0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1RD_1LF1RC_0RE0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1038_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_0RE1RB_1RF1RA_0RA0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_0LE1LB_1LF1LA_0LA0LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1038_16 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_0RE0LC_1RA1RF_0RA---_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0LA---_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1038_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_0LE0LD_1RF1LD_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_0RE0RD_1LF1RD_0LA0RD_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.
