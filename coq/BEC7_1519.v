(* BEC7_1519.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1519) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1519_00 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RC1LB_0LE0RA_1LE0LF_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1519_01 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD---_0RA1LE_0LF0LC_0LG0RD_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1519_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LF_1LA---_1LG1RE_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1519_03 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE1LF_1LF---_1LG1RG_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1519_04 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RF_0RE1RE_0LF---_0RA1LG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LF_0LE1LE_0RF---_0LA1RG_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B G D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1519_05 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_0LD0LE_0LG1LA_0RC---_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_0RD0RE_0RG1RA_0LC---_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1519_06 : ~halts (TM_from_str "1RB0RE_0LC---_0LC0LD_1LE1RG_0RF1RG_1RA1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_0RC0RD_1RE1LG_0LF1LG_1LA1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1519_07 : ~halts (TM_from_str "1RB0RE_0LC---_1RD1LC_0RF1RA_0RD1RE_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1LD1RC_0LF1LA_0LD1LE_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1519_08 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LC_1RA0LF_0RA1LA_1LD0LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1519_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LC1LB_1LF0RG_1RF1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RC1RB_1RF0LG_1LF1LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1519_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LE0RD_0LF0RG_1RG1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RE0LD_0RF0LG_1LG1RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1519_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LE0RD_0LF1RG_1RG1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RE0LD_0RF1LG_1LG1RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1519_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1RF0RG_0LB0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1LF0LG_0RB0RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1519_13 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1LD1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1RD1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1519_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF0RG_1RE1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF0LG_1LE1LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1519_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RG_1RE1RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LG_1LE1LD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1519_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LC_0LE0LF_1RA1LC_1RG0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1LD0RC_0RE0RF_1LA1RC_1LG0LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1519_17 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LF0LD_0RE1LE_0LC0RA_1LG1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1519_18 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1519_19 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_1LE1RD_0RC0LE_1RG0RG_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_1RE1LD_0LC0RE_1LG0LG_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1519_20 : ~halts (TM_from_str "1RB0RF_0RC0RE_1RD0RE_1LE---_1RF1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LE_1LD0LE_1RE---_1LF1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1519_21 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD1RE_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LC_0LD1LE_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1519_22 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RC1LD_1LC1LE_1RA---_1RG1RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1LC1RD_1RC1RE_1LA---_1LG1LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1519_23 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RD0LC_1LB1RE_0RA1LF_---1RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RF_0LD0RC_1RB1LE_0LA1RF_---1LG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1519_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE1LD_1LC0LD_0RG1RA_1RE1LF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE1RD_1RC0RD_0LG1LA_1LE1RF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.
