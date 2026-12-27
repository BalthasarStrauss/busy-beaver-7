(* BEC7_464.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 464) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_464_00 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_1LC0LD_---1LF_1RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_1RC0RD_---1RF_1LG0LF_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_464_01 : ~halts (TM_from_str "1RB1RA_1RC0RE_0LD0LE_1RG0LC_1LF1LD_0LB---_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_464_02 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD---_1LE0RG_1RA0LF_0LE1LD_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD---_1RE0LG_1LA0RF_0RE1RD_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_464_03 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RD_1LE1LG_0LF0LE_1RF0RC_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0LD_1RE1RG_0RF0RE_1LF0LC_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_464_04 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0LD_1LB---_1RF0LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_464_05 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_0LE1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_0RE1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_464_06 : ~halts (TM_from_str "1RB1RC_1LA---_0RG1LD_1RA0RE_1LF1RE_1LD0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LG1RD_1LA0LE_1RF1LE_1RD0RF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_464_07 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA1RD_1LE0RD_0LE0LC_---1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA1LD_1RE0LD_0RE0RC_---1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_464_08 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_464_09 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_464_10 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_0RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_464_11 : ~halts (TM_from_str "1RB1RC_1LC---_1RE1RD_0RE0LD_1LF0RA_1LG1RF_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LE1LD_0LE0RD_1RF0LA_1RG1LF_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_464_12 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1LG_1RE0LC_1RF1RA_1RG1RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0RD1RG_1LE0RC_1LF1LA_1LG1LF_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_464_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RE_1LC1LE_1LG1LF_1LA---_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_464_14 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD0LC_0RE1RB_1LF0RG_0RA0LF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD0RC_0LE1LB_1RF0LG_0LA0RF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_464_15 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA0RE_0RF0LB_0LB1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA0LE_0LF0RB_0RB1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C D [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_464_16 : ~halts (TM_from_str "1RB1RD_1RC1RB_0RD1RF_1LE0RD_0LE1LA_---0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LB_0LD1LF_1RE0LD_0RE1RA_---0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_464_17 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RE1RF_1LC1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LE1LF_1RC1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_464_18 : ~halts (TM_from_str "1RB1RE_0LC1RE_1LD1LC_1RB1LF_1RB0RE_0LG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_464_19 : ~halts (TM_from_str "1RB1RE_0RC---_0RD0LA_0RE0RA_1LF0RD_0LF1RG_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_0LD0RA_0LE0LA_1RF0LD_0RF1LG_1RC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_464_20 : ~halts (TM_from_str "1RB1RE_0RC0LB_0LD1RE_1LB1RD_1LA0RF_1RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_0RD1LE_1RB1LD_1RA0LF_1LD0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_464_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_1LE1RD_0LF0LE_1RA0RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD---_1RE1LD_0RF0RE_1LA0LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_464_22 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RC1RD_0RF0LA_1LB1RE_1RE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LC1LD_0LF0RA_1RB1LE_1LE0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_464_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LC1LB_0LF1RG_1LG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE0RD_0RC1RB_0RF1LG_1RG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_464_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB1RF_0LD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB1LF_0RD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
