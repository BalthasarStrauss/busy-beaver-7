(* BEC7_089.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 89) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_089_00 : ~halts (TM_from_str "1RB1RE_1LC0LB_0RA1RD_1RF1LB_0RF---_1RG0RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_0LA1LD_1LF1RB_0LF---_1LG0LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_089_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0RD_0RC1LB_---0RF_0LG0LF_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C D [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_089_02 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_0RF0LE_0LD1LC_0RA1RF_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_0LF0RE_0RD1RC_0LA1LF_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_089_03 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD0RE_1RE0LB_1LB0RD_0LB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD0LE_1LE0RB_1RB0LD_0RB1RG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_089_04 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD1RG_0RE0RG_1LF0RE_0LF0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LC_1LD1LG_0LE0LG_1RF0LE_0RF0RA_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_089_05 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RC_1LE0LD_0RA1RC_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD1LC_1RE0RD_0LA1LC_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_089_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD1RF_1LE1RD_0RC0LE_1LA0RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD1LF_1RE1LD_0LC0RE_1RA0LB_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_089_07 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RF_0LD0LA_1LD0RE_1LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LF_0RD0RA_1RD0LE_1RA1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_089_08 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD0RC_0LA1LD_0LF1LD_---1LA_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_089_09 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD0LA_1LA0RG_1LF0RE_0LF0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LD_0LD0RA_1RA0LG_1RF0LE_0RF0RC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_089_10 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LB_1LE1LC_0RF0RC_0LD1RG_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_089_11 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_1LC0LD_1RE0RF_1RA1RG_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_1RC0RD_1LE0LF_1LA1LG_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_089_12 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1LC_1RA1RE_0LF1LF_1RG0LE_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_089_13 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LC1LA_0RE1RG_0LA1RE_1LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LD_0RC1RA_0LE1LG_0RA1LE_1RC0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_089_14 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA1RD_1LE0RD_0LE1LC_0RB0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA1LD_1RE0LD_0RE1RC_0LB0RA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_089_15 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB1LD_1RC---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB1RD_1LC---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_089_16 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RF_1LE1RD_0LE1LA_---0RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD0LF_1RE1LD_0RE1RA_---0LG_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_089_17 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1LC_1LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1RC_1RD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_089_18 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0LD_0LC1LE_1LC0RG_1LF1RC_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LA0RD_0RC1RE_1RC0LG_1RF1LC_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_089_19 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0RD_---1LE_1LB1RG_1RD0RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0LD_---1RE_1RB1LG_1LD0LG_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_089_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RD1RA_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LD1LA_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_089_21 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1RA_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1LA_1RA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_089_22 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_0LF1LA_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_0RF1RA_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_089_23 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_0LC1LB_1RF1LC_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_0RC1RB_1LF1RC_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_089_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_0RB0LD_---0RF_1RG0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1LC_0LB0RD_---0LF_1LG0LA_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.
