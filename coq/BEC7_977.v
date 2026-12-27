(* BEC7_977.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 977) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_977_00 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA0RC_1LE---_1LB0LF_0LD1LG_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_977_01 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0LF_0RG1LE_1RC0LE_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0RF_0LG1RE_1LC0RE_1LA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA1RF_1LE0RD_0LE1LA_---0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LB_1RA1LF_1RE0LD_0RE1RA_---0LG_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_03 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1LE_---1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1RE_---1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_977_04 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD0RA_1LE0RB_0RA0LF_0LE0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_0LD0LA_1RE0LB_0LA0RF_0RE0RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_05 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RG_0RE---_1LF0RE_0LF0LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LG_0LE---_1RF0LE_0RF0RA_0RF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_977_06 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD0LB_0LE0LG_1RF0LE_0RF0RA_---1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF0RB_---1RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF0LB_---1LG_0RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_977_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD0RG_---1LA_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_09 : ~halts (TM_from_str "1RB1RE_1RC0RE_0RD0RG_1LA---_1LF0RE_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_0LD0LG_1RA---_1RF0LE_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_977_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RD0LC_1LE1LF_1LC1RE_1RG0RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LD0RC_1RE1RF_1RC1LE_1LG0LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_11 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LB_1LE1LG_1RF1LE_0RA0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_977_12 : ~halts (TM_from_str "1RB1RF_0RC0RD_1RD1RE_1LB0LD_0RF---_1LG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1LD1LE_1RB0RD_0LF---_1RG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_977_13 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RC_0LE0LD_0RA1LF_1LE0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LC_0RE0RD_0LA1RF_1RE0LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_977_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE0RG_0LE0LA_1LE0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE0LG_0RE0RA_1RE0LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_15 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD---_0RE0RF_0LA1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD---_0LE0LF_0RA1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0101 *)
Lemma bec7_977_16 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD0LB_1RE0RG_0RA0LF_0RE1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD0RB_1LE0LG_0LA0RF_0LE1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_977_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_0RD0RC_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_0LD0LC_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_977_18 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0RD_0RB1RD_0LA0LE_1RD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0LD_0LB1LD_0RA0RE_1LD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_977_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_1LE0LC_1LF1LG_0RB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RF0RD_1RE0RC_1RF1RG_0LB0LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_977_20 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RE0LC_0RA1RE_0LG---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_0RG---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_977_21 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LB1RC_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_1RB1LC_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_22 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RD_1LA1RE_0RC1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LD_1RA1LE_0LC1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_977_23 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_---1LG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_---1RG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_977_24 : ~halts (TM_from_str "1RB1RF_1RC0RC_0RD1RD_1LE0LB_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0LD1LD_1RE0RB_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
