(* BEC7_714.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 714) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_714_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_0RB1RF_1RG1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_0LB1LF_1LG1LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_714_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF---_1RA1RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF---_1LA1LG_1LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_714_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RA1RF_1LA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LA1LF_1RA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_714_03 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RB1RF_0RA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LB1LF_0LA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_714_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_0RG0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_0LG0RD_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_714_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RD0RF_0RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LD0LF_0LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_714_06 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LG0LD_1RE0RE_0LF0RA_0LE1LB_1LD---") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [1;0;1;1] [0;0;1;1] [1;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_714_07 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RD1LB_0RE0RD_1LE0LB_---0LG_1RA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_714_08 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RG_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_714_09 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LE1LD_0LC0LD_0RF1RB_0RA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LF_1RE1RD_0RC0RD_0LF1LB_0LA0LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=00 d1=1 *)
Lemma bec7_714_10 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD---_1LE0RD_0LE0LF_1LG1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD---_1RE0LD_0RE0RF_1RG1LG_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_714_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_1RE1LF_---1RA_0LE0LA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_1LE1RF_---1LA_0RE0RA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_714_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1RE0RF_1RA1RF_0RD0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1LE0LF_1LA1LF_0LD0RB_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_714_13 : ~halts (TM_from_str "1RB1RB_1RC---_1LD1RA_1LF0RE_1RD1RE_1RC0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_1RD1LA_1RF0LE_1LD1LE_1LC0RG_0RF1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=10 *)
Lemma bec7_714_14 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LG_1RE0RA_1RF0LB_1LC0RE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RG_1LE0LA_1LF0RB_1RC0LE_0RC1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F C G [1] [0] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_714_15 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD0LC_0RD1RE_0RG1LF_1LC1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD0RC_0LD1LE_0LG1RF_1RC1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_714_16 : ~halts (TM_from_str "1RB1RC_1LA---_0RF0LD_0LC1LE_1LC0RG_1RG0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LF0RD_0RC1RE_1RC0LG_1LG0LA_1LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_714_17 : ~halts (TM_from_str "1RB1RC_1LA---_0RG0RD_1LE0RD_0LE1LF_1RA1RD_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_0LG0LD_1RE0LD_0RE1RF_1LA1LD_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_714_18 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF0RG_1LD1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF0LG_1RD1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_714_19 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LG_---1RG_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RG_---1LG_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_714_20 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_714_21 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_0LE1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_0RE1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_714_22 : ~halts (TM_from_str "1RB1RC_1LC---_---1RD_1RA0LE_0LD1LF_1LD0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_---1LD_1LA0RE_0RD1RF_1RD0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_714_23 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LC1LD_0RE1LA_0RF1RD_0LA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LB_0RC1RD_0LE1RA_0LF1LD_0RA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_714_24 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE0LD_0LC1LB_1RF1LF_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LE0RD_0RC1RB_1LF1RF_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
