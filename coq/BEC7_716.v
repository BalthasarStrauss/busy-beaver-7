(* BEC7_716.v — 22 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 716) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_716_00 : ~halts (TM_from_str "1RB1RF_0LC0RF_0RD0LC_1LE1RB_1LC1RE_1RG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_0LD0RC_1RE1LB_1RC1LE_1LG0LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_716_01 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RA0RD_1LE1RD_0LC0LE_1LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_1LA0LD_1RE1LD_0RC0RE_1RC1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_716_02 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0LA_0RG1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0RA_0LG1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_716_03 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RE_1LB---_0RA1RF_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LE_1RB---_0LA1LF_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_716_04 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LE0LB_1RF1LC_1LE0RG_1RA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat C G F [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_716_05 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RF1LD_1LE0LD_0RA1RC_1RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0LF1RD_1RE0RD_0LA1LC_1LG1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_716_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC0RE_1LB0RA_0RD---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC0LE_1RB0LA_0LD---_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_716_07 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1LE0LG_1RE0RA_0RC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1RE0RG_1LE0LA_0LC0LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_716_08 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LA0RG_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_716_09 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LC0LD_1LE1LC_1RF1LD_1RA0RF_0RD---") c0.
Proof. solve_bec7_vm 1000%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_716_10 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LC1LD_---0LE_1RA1RG_1LE1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LF_0RC1RD_---0RE_1LA1LG_1RE1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_716_11 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD---_1RA0RE_1LF1RE_0LD0LF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD---_1LA0LE_1RF1LE_0RD0RF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_716_12 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD1RE_1LB1RD_0LA---_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_0LD1LE_1RB1LD_0RA---_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_716_13 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RB1LD_1LC0LD_1RG1RF_1LC---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_0LB1RD_1RC0RD_1LG1LF_1RC---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_716_14 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0RB_0LD1RE_0LF0RB_1LG1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0LB_0RD1LE_0RF0LB_1RG1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_716_15 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD---_1LE1RF_0LE1LA_0RD1RB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD---_1RE1LF_0RE1RA_0LD1LB_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_716_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LA0LD_0LE1LB_0RF0LD_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RA0RD_0RE1RB_0LF0RD_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_716_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0RE1LB_1RF1RD_1LC1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0LE1RB_1LF1LD_1RC1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_716_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_0LF---_1RA0RE_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_0RF---_1LA0LE_0RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_716_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0RF_1RA1RF_0RD0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RB_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_716_20 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LC1LA_0RF0RE_1LA---_1LC1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_0RC1RA_0LF0LE_1RA---_1RC1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_716_21 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE0LD_0LB---_1LF1LE_1RA1LC_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
