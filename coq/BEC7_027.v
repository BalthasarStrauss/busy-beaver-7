(* BEC7_027.v — 24 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 27) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_027_00 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1RB1LE_---0LF_1LD0LA_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_027_01 : ~halts (TM_from_str "1RB1RA_0LB1LC_1LD0RE_1RA1LB_---1RF_0RG1RC_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RB1RC_1RD0LE_1LA1RB_---1LF_0LG1LC_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_027_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LA_0RF---_1RG0RA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RA_0LF---_1LG0LA_0RA0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_027_03 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_1RG0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_1LG0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_027_04 : ~halts (TM_from_str "1RB1RB_0RC0LG_1RD0RA_0LE---_1RF1RE_1LB0RE_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RG_1LD0LA_0RE---_1LF1LE_1RB0LE_0RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_027_05 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF0RG_0LA1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF0LG_0RA1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_027_06 : ~halts (TM_from_str "1RB1RD_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_027_07 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LC0LD_0RE0LA_1RF1LA_1LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RC0RD_0LE0RA_1LF1RA_1RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_027_08 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RC_0LE1RA_0LF1LF_1LD1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_027_09 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LC1LA_1RE1LD_---0RF_0RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LD_0RC1RA_1LE1RD_---0LF_0LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_027_10 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1RC_1LE0RC_1RG0LF_0LE1LD_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LD1LC_1RE0LC_1LG0RF_0RE1RD_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_027_11 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RA1LD_1LC0LD_1RA1RA_0RG0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LF_0LA1RD_1RC0RD_1LA1LA_0LG0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_027_12 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE0RD_1LA1RD_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_1LE0LD_1RA1LD_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_027_13 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE1RG_0LE0LA_1LE0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE1LG_0RE0RA_1RE0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_027_14 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LG_0RE0LD_1LC1RA_0RB---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RG_0LE0RD_1RC1LA_0LB---_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_027_15 : ~halts (TM_from_str "1RB1RG_0LC0LB_0RD1LB_1RE0RD_0RF1RC_1RG1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RB_0LD1RB_1LE0LD_0LF1LC_1LG1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_027_16 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0LE0LD_1RE0RF_1LD1RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0RE0RD_1LE0LF_1RD1LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_027_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0LC1RG_0LF1LB_1RA---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0RC1LG_0RF1RB_1LA---_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_027_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE1LC_0RF---_1LG0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE1RC_0LF---_1RG0LG_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_027_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF0RD_1LE1RD_0LC0LE_0RB1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF0LD_1RE1LD_0RC0RE_0LB1LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_027_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_0LE0LD_1LF0LC_0RA1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_0RE0RD_1RF0RC_0LA1LB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_027_21 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RD_1RA1RE_1LF0RE_0LF1LD_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LD_1LA1LE_1RF0LE_0RF1RD_0LC1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_027_22 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD---_0LE1LD_1RA0LD_1LE0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD---_0RE1RD_1LA0RD_1RE0LG_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_027_23 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD---_1LE1RC_0RG0LF_0LD0LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD---_1RE1LC_0LG0RF_0RD0RE_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
