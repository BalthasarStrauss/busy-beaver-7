(* BEC7_1703.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1703) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1703_00 : ~halts (TM_from_str "1RB0RC_0LB1RC_0RD0RB_1LE---_1LF1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB1LC_0LD0LB_1RE---_1RF1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1703_01 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0RD_1RE1RC_1LF1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1RF0LD_1LE1LC_1RF1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1703_02 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0RF_0RE1LG_1RF1RE_1LD1RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1RD0LF_0LE1RG_1LF1LE_1RD1LA_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1703_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD1RC_0RE0LD_1LF1RE_1RF1LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_1RD1LC_0LE0RD_1RF1LE_1LF1RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1703_04 : ~halts (TM_from_str "1RB0RD_0RC1RA_0LD1RA_1LE1RG_0RF0LE_0LC0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LA_0RD1LA_1RE1LG_0LF0RE_0RC0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1703_05 : ~halts (TM_from_str "1RB0RD_1LC0LF_0RA1LB_---0LE_1RA1LE_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1703_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_0LB0RE_1LF---_1RG0RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_0RB0LE_1RF---_1LG0LF_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_07 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA0RF_1LE1RD_0LA0LE_1LA1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_0RA0LF_1RE1LD_0RA0RE_1RA1LF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1703_08 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LG_1LF0RF_1RB0LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1703_09 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE1RD_1LF0RF_0LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1703_10 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE---_1LF1RE_1LG0RG_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_11 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LC0RG_1LF1RE_0LA0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RC0LG_1RF1LE_0RA0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1703_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA1LD_1LC0LB_1RF0RA_1LD1RA_0LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat D E A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_13 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LC1LD_1RA1LD_0LF1RE_1RF1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RC1RD_1LA1RD_0RF1LE_1LF1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1703_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_0RF0RG_1LA0RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_0LF0LG_1RA0LE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1703_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0LE0RC_0RF1RC_1RA1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0RE0LC_0LF1LC_1LA1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_0LF1RF_1RG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_0RF1LF_1LG0RA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1703_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE1LD_0LE---_1RF0LB_1LA1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_18 : ~halts (TM_from_str "1RB0RE_1RC0RD_0RD0RG_1RE1LA_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LD_0LD0LG_1LE1RA_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_19 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1703_20 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD---_1RE0RG_1LF0RA_1RB1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD---_1LE0LG_1RF0LA_1LB1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1703_21 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0LC_1LE1RA_1RB0LE_1RD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0RC_1RE1LA_1LB0RE_1LD0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_22 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE0LC_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE0RC_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1703_23 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD1RC_1RB0RF_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD1LC_1LB0LF_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1703_24 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD1LB_1RA0RD_1LF1LB_0LC1LG_0RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
