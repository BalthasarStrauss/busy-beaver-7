(* BEC7_1823.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1823) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1823_00 : ~halts (TM_from_str "1RB---_1LC0RA_0LE0LD_0LC0LE_1RF1RA_1RE0RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE0RD_0RC0RE_1LF1LA_1LE0LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1823_01 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE1LD_1LF1RF_1RA0RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE1RD_1RF1LF_1LA0LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1823_02 : ~halts (TM_from_str "1RB---_1LC0RB_0LF0LD_1LE0RF_0LF1LE_1RA1LG_0LC1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1823_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1RE0LD_0RE0RF_0LG1LA_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1823_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB0LA_1RF1RB_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RB0RA_1LF1LB_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1823_05 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_0LC0LE_0RA1RF_1LD1RG_0RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LC0RD_0RC0RE_0LA1LF_1RD1LG_0LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1823_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0LD_1RE1RB_1RD1RG_0RB1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC0RD_1LE1LB_1LD1LG_0LB1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1823_07 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0LG_0RB1RF_1RB0RE_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0RG_0LB1LF_1LB0LE_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1823_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC0RD_0RB0LF_0LE1RA_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC0LD_0LB0RF_0RE1LA_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1823_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_1RC1RD_0RB0LF_0LE1LC_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_1LC1LD_0LB0RF_0RE1RC_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1823_10 : ~halts (TM_from_str "1RB---_1LC1LD_0LF0RB_1RE0LD_0RE0RB_0RG1LF_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1823_11 : ~halts (TM_from_str "1RB---_1LC1LE_1RD1LB_0RA1RD_1LG1RF_1RE0RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1LD1RB_0LA1LD_1RG1LF_1LE0LE_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1823_12 : ~halts (TM_from_str "1RB---_1LC1LF_1LD1RC_1LE0LE_1LA1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1823_13 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0LD_0RD0RB_1LA0LG_1RD0LF_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1823_14 : ~halts (TM_from_str "1RB---_1LC1LG_1LD1RC_0LE0LD_0RF0LG_1RG1RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD1LC_0RE0RD_0LF0RG_1LG1LA_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1823_15 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF0RE_0RD0LB_1RC1RA_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1823_16 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RE1RF_1RB1RF_0RE1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LE1LF_1LB1LF_0LE1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1823_17 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1823_18 : ~halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LB1RE_1LF1LE_0LB0RG_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LD0RC_1RB1LE_1RF1RE_0RB0LG_0LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1823_19 : ~halts (TM_from_str "1RB---_1LC1RA_1LD0LC_1LE0RF_0RD0RG_1RA1RE_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD0RC_1RE0LF_0LD0LG_1LA1LE_0LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1823_20 : ~halts (TM_from_str "1RB---_1LC1RA_1LE0LD_0LB0LC_1RF0LG_1RD0RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RE0RD_0RB0RC_1LF0RG_1LD0LG_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1823_21 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0LB0LC_0RF1LD_0RG0RC_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_0RB0RC_0LF1RD_0LG0LC_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1823_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_0RF0RG_1RB0RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_0LF0LG_1LB0LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1823_23 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE0LC_0RF1RE_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE0RC_0LF1LE_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1823_24 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1RE0RG_1RB1RF_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1LE0LG_1LB1LF_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
