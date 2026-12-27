(* BEC7_747.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 747) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_747_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_0LC1LB_0LB1RF_1RB0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_0RC1RB_0RB1LF_1LB0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_747_01 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LC0LD_0RE0LA_1RF---_1RG1RE_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RC0RD_0LE0RA_1LF---_1LG1LE_0LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_747_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC0RG_1RF0RD_0RA1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC0LG_1LF0LD_0LA1LE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_747_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC1LC_1RF1RG_0RA1RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC1RC_1LF1LG_0LA1LE_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_747_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_0RG0RF_1LF1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_0LG0LF_1RF1LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_747_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RG_1RD1RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LG_1LD1LD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_747_06 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RE_0LF0LB_0RG0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LE_0RF0RB_0LG0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_747_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_1LB0LD_0LF0RA_1RC---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_1RB0RD_0RF0LA_1LC---_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_747_08 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1LF_0LA0RD_0LF0LG_1LC0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_747_09 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD0RG_1RE0RB_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RF_0LD0LG_1LE0LB_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_747_10 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0LA_1LA1RG_1LF1RE_0LC0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD0RA_1RA1LG_1RF1LE_0RC0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_747_11 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0RF_0LA0LD_1LD1RE_1LA1RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD0LF_0RA0RD_1RD1LE_1RA1LF_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_747_12 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LE1LD_0LC0LD_1LF---_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_747_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1LB_1LE---_1RF1LG_0RA1RF_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_747_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD---_1LE0LD_1RB1LD_1RG0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD---_1RE0RD_1LB1RD_1LG0LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_747_15 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE---_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE---_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_747_16 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LB1RE_1LA---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RB1LE_1RA---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_747_17 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1RE---_1LA1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1LE---_1RA1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_747_18 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE0LD_1LB0LD_1RB0RE_0LC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE0RD_1RB0RD_1LB0LE_0RC1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_747_19 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC1LD_1RE1RF_0RG0LA_1RD0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC1RD_1LE1LF_0LG0RA_1LD0RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_747_20 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_1RA1LF_0RB0LD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_747_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_747_22 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1RC_0RB0LD_1RA0RE_1RG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1LC_0LB0RD_1LA0LE_1LG1LE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_747_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB0LG_0LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB0RG_0RC0LC_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_747_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1RE1LC_---0RF_1RB1RG_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1LE1RC_---0LF_1LB1LG_0LE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
