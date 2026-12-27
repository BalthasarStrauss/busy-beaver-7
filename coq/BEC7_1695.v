(* BEC7_1695.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1695) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1695_00 : ~halts (TM_from_str "1RB1RF_0RC0LB_0LD1RE_1LB1RD_0RF---_1RD1RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_0RD1LE_1RB1LD_0LF---_1LD1LG_1RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RC_0LD0LE_1RA1RC_---0RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LC_0RD0RE_1LA1LC_---0LG_0RA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_02 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RG_1RE1LA_0LE1LA_1LE0RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LG_1LE1RA_0RE1RA_1RE0LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_03 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RG_1LE1RD_0LE1LA_1LE0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LG_1RE1LD_0RE1RA_1RE0LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1695_04 : ~halts (TM_from_str "1RB1RF_1LC---_1LD0RD_1LE1LD_1RA0LG_1LE0RF_0LB1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1695_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1LE0LD_0RF0LC_0RB1RA_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1RE0RD_0LF0RC_0LB1LA_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1695_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_0LC1LB_1RD0LA_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1LE0RD_0RC1RB_1LD0RA_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_07 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LD_1LE0RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD1RD_1RE0LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1695_08 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_0RG---_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_0LG---_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_09 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0RB_0RF1RE_---1RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0LB_0LF1LE_---1LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_10 : ~halts (TM_from_str "1RB1RF_1RC1RE_0LC0RD_1LA1RD_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0RC0LD_1RA1LD_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_11 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RB_0LB---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LB_0RB---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_1695_12 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1RF0RB_0RG1RC_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1LF0LB_0LG1LC_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_13 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0RD_1LE1RD_0LC0LE_0RG1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF0LD_1RE1LD_0RC0RE_0LG1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_1695_14 : ~halts (TM_from_str "1RB1RG_0LC1LF_1LE0LD_1LB1LG_1RF1LE_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F A [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1695_15 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RF_1LE1RD_0RC0LE_0RG0LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LF_1RE1LD_0LC0RE_0LG0RC_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1695_16 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RD_1LB1LE_0RF1RE_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LD_1RB1RE_0LF1LE_1RD0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_17 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD---_1LE1RD_0LF0LE_1LG0RD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD---_1RE1LD_0RF0RE_1RG0LD_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1695_18 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RB_1LE0LE_1LF0LD_0RB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0LB_1RE0RE_1RF0RD_0LB0LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_19 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RC0RF_0RG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LC0LF_0LG---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1695_20 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RC1RF_1LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LC1LF_1RA---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1695_21 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RC_0LD1LE_1RD1LA_0RB0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LC_0RD1RE_1LD1RA_0LB0LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1695_22 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0RD_1LF1RE_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0LD_1RF1LE_1RB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_1695_23 : ~halts (TM_from_str "1RB1RG_1LC0RG_---0LD_1LE0LG_1LF1LB_1LG---_1RA1RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=00 d1=1 *)
Lemma bec7_1695_24 : ~halts (TM_from_str "1RB1RG_1LC1RA_---1RD_0LD0RE_1LF1RE_1LA0LC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_---1LD_0RD0LE_1RF1LE_1RA0RC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G D D [0;0] [0;0] [1] [0] 5000%N. Qed.
