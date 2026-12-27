(* BEC7_465.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 465) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_465_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RB_0RG0RF_1LD---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LB_0LG0LF_1RD---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_465_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LC1LB_0LF---_1RG1RF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE0RD_0RC1RB_0RF---_1LG1LF_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_465_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LG0LD_1LE1LC_1RF1RA_0LB0RE_---1LF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_465_03 : ~halts (TM_from_str "1RB1RE_1LC1LD_1LD1LC_1RA0LF_1LD0RE_0LG1LB_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_465_04 : ~halts (TM_from_str "1RB1RE_1LC1LG_0LD0LC_1RE1LC_0RF---_1RA0RE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C F A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_465_05 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_1LE0RD_1LG0RF_1RD0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_1RE0LD_1RG0LF_1LD0RB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_465_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RF_0RD---_0RG1LF_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LF_0LD---_0LG1RF_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_465_07 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RC_0LA1LD_0LF0LF_1LA1LG_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_465_08 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_1LA---_1LF0RE_0LF0LA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_1RA---_1RF0LE_0RF0RA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_465_09 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1LE_---0LC_1LF1LC_1RG1RF_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1RE_---0RC_1RF1RC_1LG1LF_0LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B C (@nil Sym) (@nil Sym) [0;1] [1;1] [0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_465_10 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LE0LD_1LB1LB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_465_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RG1LD_1RB0LD_1RF0RE_1RA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LG1RD_1LB0RD_1LF0LE_1LA1LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_465_12 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1LE_1LB1RD_0RA1RG_---0RG_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1RE_1RB1LD_0LA1LG_---0LG_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_465_13 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE---_1RB0LE_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE---_1LB0RE_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_465_14 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RC_0LE0LD_1RA1LE_0RG0RB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LC_0RE0RD_1LA1RE_0LG0LB_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_465_15 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RG_1LE1RD_0LE1LA_1LE0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LG_1RE1LD_0RE1RA_1RE0LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_465_16 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE1RG_0LE0LA_1LE0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE1LG_0RE0RA_1RE0LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_465_17 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_0LB0LC_0LF0RD_1RG0LE_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E G A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_465_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0RD_1LE1RD_0LC0LE_---1LG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0LD_1RE1LD_0RC0RE_---1RG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_465_19 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA1RD_1LE0RD_0LE0LC_---1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA1LD_1RE0LD_0RE0RC_---1LG_0LD1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_465_20 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG1LD_0RE0LD_0LG1RA_0RB---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LG1RD_0LE0RD_0RG1LA_0LB---_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_465_21 : ~halts (TM_from_str "1RB1RF_1LC1LB_---0LD_1RE0LG_0RE1LF_1RA0LG_0LD1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_465_22 : ~halts (TM_from_str "1RB1RF_1LC1LB_---0LD_1RE0LG_0RE1LF_1RA1RG_0LD1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_465_23 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA1RD_0RF0LB_1RC1LB_0LE0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_465_24 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RF_1RB1LA_0RG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LF_1LB1RA_0LG0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
