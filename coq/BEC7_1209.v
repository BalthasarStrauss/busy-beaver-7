(* BEC7_1209.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1209) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1209_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_---1RD_1LE0RD_0LE1LA_0RG1RD_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_---1LD_1RE0LD_0RE1RA_0LG1LD_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1209_01 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RE_0LC1RA_1LF0RG_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD1LE_0RC1LA_1RF0LG_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1209_02 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LC1LD_0LF1LE_1RB1LE_0LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1209_03 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RF_0LG1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LF_0RG1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=00 d1=1 *)
Lemma bec7_1209_04 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_0LA1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_0RA1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1209_05 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1RC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1LC1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1209_06 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD1LC_0LA0RD_1LF0LE_1LC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1209_07 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD1LC_0LA0RD_1LF0LE_1RC0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1209_08 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_1LE0RG_0RC0LF_0LE0RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_1RE0LG_0LC0RF_0RE0LG_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1209_09 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RG_0RA1LF_1LF1RE_0LD0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LG_0LA1RF_1RF1LE_0RD0RF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1209_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_0RA0LE_1LF1RE_0LD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0LA_0LA0RE_1RF1LE_0RD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1209_11 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0RB_0LD1LE_1RF1RG_---1RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0LB_0RD1RE_1LF1LG_---1LA_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1209_12 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0LA_0RE1LA_1LF0RD_0LF1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0RA_0LE1RA_1RF0LD_0RF1RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1209_13 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RB_0RG1RF_1RG---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LB_0LG1LF_1LG---_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1209_14 : ~halts (TM_from_str "1RB1RE_1LC0RC_1LD1LC_1RA0LF_1LD0RE_0LG1LB_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1209_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_1RD1LB_0RA1LF_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_---1RD_1LD1RB_0LA1RF_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1209_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0RB_0RF1LE_0LG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0LB_0LF1RE_0RG1LF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1209_17 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RB_1LE1LD_1RF0LD_0LA0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0LB_1RE1RD_1LF0RD_0RA0LA_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat F E (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1209_18 : ~halts (TM_from_str "1RB1RE_1RC1LF_0LD0RF_0LD0LA_1LD0RE_1LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RF_0RD0LF_0RD0RA_1RD0LE_1RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1209_19 : ~halts (TM_from_str "1RB1RE_1RC1RF_1LD0RB_1RE0LE_0LD1LC_1RC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1RD0LB_1LE0RE_0RD1RC_1LC1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1209_20 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD---_0LD1LA_1LD0RE_0RG1LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_1LD---_0RD1RA_1RD0LE_0LG1RE_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1209_21 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD0RF_0LD0LA_1LD0RE_1LA1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD0LF_0RD0RA_1RD0LE_1RA1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1209_22 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RG1LD_1RB0LD_1RF0RE_1RA1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1LG1RD_1LB0RD_1LF0LE_1LA1LC_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1209_23 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD0LE_1RE0RF_1LG1RA_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD0RE_1LE0LF_1RG1LA_0RE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1209_24 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD1LE_1RA1RC_0RG1RD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD1RE_1LA1LC_0LG1LD_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
