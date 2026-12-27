(* BEC7_2030.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2030) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2030_00 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RF_1LB0RG_0LB1LF_---1RA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LF_1RB0LG_0RB1RF_---1LA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2030_01 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2030_02 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RA_1LE1RD_0LF0LE_1LA1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LA_1RE1LD_0RF0RE_1RA1LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2030_03 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RD0RC_1LE1LA_1LG0LF_1LD---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2030_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_---0RD_1LE1RD_0LF0LE_1RA0RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_---0LD_1RE1LD_0RF0RE_1LA0LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2030_05 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2030_06 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1RA_1LE0RG_0LE0LF_1RA0LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD1LA_1RE0LG_0RE0RF_1LA0RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2030_07 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LD0RA_1RF1LE_0LB---_1RG1LF_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2030_08 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RG_0LE0LD_1RE0RB_1LD1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LG_0RE0RD_1LE0LB_1RD1RA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2030_09 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD1RF_1LE1LG_1RD0LF_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_1LD1LF_1RE1RG_1LD0RF_0LB0RE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2030_10 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RE1RA_1LB1RD_0RF1RC_0LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LE1LA_1RB1LD_0LF1LC_0RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2030_11 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RD0LC_1LE0RB_1LF---_1LG1LC_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0LD0RC_1RE0LB_1RF---_1RG1RC_0RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_2030_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1LC_1LF---_0RG0RF_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1RC_1RF---_0LG0LF_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2030_13 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1RB_1LF0RG_0RA1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1LB_1RF0LG_0LA1LB_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2030_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LC1LD_0LG0LE_1RF0LE_0RF0RB_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2030_15 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_0LE0LG_1RA1RF_1LD0LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2030_16 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LA0RC_1LB1RE_0LF0LD_---1LG_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_2030_17 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LC1LA_1LC0RD_0RG1RF_0LA1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RE_0RC1RA_1RC0LD_0LG1LF_0RA1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2030_18 : ~halts (TM_from_str "1RB1RD_1RC1RF_0RD---_1LE0RD_0LE1LA_0RG1LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0LD---_1RE0LD_0RE1RA_0LG1RD_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_2030_19 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0RG_1LE0RD_0LE1LA_0RC1LD_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA0LG_1RE0LD_0RE1RA_0LC1RD_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2030_20 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA1LD_1LE0RD_0LE1LA_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA1RD_1RE0LD_0RE1RA_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2030_21 : ~halts (TM_from_str "1RB1RE_0RC---_0LC1LD_1RA1RG_0RF1RF_0LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0RC1RD_1LA1LG_0LF1LF_0RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2030_22 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RB_0LD0LE_1RF0RF_0LA0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LB_0RD0RE_1LF0LF_0RA0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2030_23 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LC0LD_1LA0LA_1LE1LF_1LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2030_24 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LC1LB_1RG1RF_0LD---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LA0RD_0RC1RB_1LG1LF_0RD---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
