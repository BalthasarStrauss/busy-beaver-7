(* BEC7_685.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 685) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_685_00 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD0RG_0LD0LE_1LF1LE_1LB---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD0LG_0RD0RE_1RF1RE_1RB---_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_685_01 : ~halts (TM_from_str "1RB0RC_0LA0RB_1RD0LC_0LE1RG_0LF1LE_1RA1LC_0RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E B D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_685_02 : ~halts (TM_from_str "1RB0RC_0LC1RE_0RA1LD_1RB1LD_1RA0LF_1LE1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_685_03 : ~halts (TM_from_str "1RB0RC_0RC0RG_1RD0LF_1LE1RD_0LF0LE_0RA1LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LG_1LD0RF_1RE1LD_0RF0RE_0LA1RE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_685_04 : ~halts (TM_from_str "1RB0RC_1LA0RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_685_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LF0LD_1RE0RF_0RD---_1RG0LF_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RF0RD_1LE0LF_0LD---_1LG0RF_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_685_06 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LD0LD_1LE---_1LF0LE_1LA0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_685_07 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0RA_1LE1LD_---0LF_1LB1RG_0LB0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_685_08 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD0RA_0LG1LE_---1LF_0LD0LD_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_685_09 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0RD0LE_0LG1LF_1LD---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_685_10 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RB_0LE0LD_1RE0RB_0LA1RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1LB_0RE0RD_1LE0LB_0RA1LG_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_685_11 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD0RB_0RE---_0LG1LF_0LF1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD0LB_0LE---_0RG1RF_0RF1RE_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0110 *)
Lemma bec7_685_12 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_1RG1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_1LG1RC_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat B E (@nil Sym) (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_685_13 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RF_1LE0RG_1RB0LE_---1RA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LF_1RE0LG_1LB0RE_---1LA_1LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_685_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1LD_0LE0RE_1RF0LF_0RA---_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1RD_0RE0LE_1LF0RF_0LA---_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_685_15 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG1LF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG1RF_1LA0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_685_16 : ~halts (TM_from_str "1RB0RE_0LC0LD_0LD1LB_1RE1LC_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_685_17 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0LD_1LB---_1RF1LE_0RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_685_18 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LC_1RA0LF_0RA1LA_1LD1LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_685_19 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RD_1LE1RG_1RF0LE_0RC1RF_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LD_1RE1LG_1LF0RE_0LC1LF_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_685_20 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1RG_1RA0RE_1LF1RE_0LD0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD1LG_1LA0LE_1RF1LE_0RD0RF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_685_21 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD0LA_1LE1LB_1LF1RE_1LC0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LG_1LD0RA_1RE1RB_1RF1LE_1RC0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_685_22 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD---_1LA0LD_1LD1RE_0RG0RE_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD---_1RA0RD_1RD1LE_0LG0LE_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_685_23 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LC_1LB1RA_1RG0RF_0LD1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD0RC_1RB1LA_1LG0LF_0RD1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_685_24 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_0LC1LG_0RB1LF_1RF1RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LE0RD_0RC1RG_0LB1RF_1LF1LA_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.
