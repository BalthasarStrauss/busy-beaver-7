(* BEC7_424.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 424) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_424_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0LC1LB_1RF1RG_0RG0RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0RC1RB_1LF1LG_0LG0LB_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_424_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LD1LC_1RA1LE_1RE0LA_1RD0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_424_02 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_---1RF_0RB0RG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_---1LF_0LB0LG_0RC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_424_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LD0LC_1LE---_1LF1LD_1RF0RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_1RD0RC_1RE---_1RF1RD_1LF0LG_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_424_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RC0LD_1LA1LG_0RB---_1RC0LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_424_05 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RC_0LE0RB_0LA1LE_1RG0LG_0LB0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_424_06 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RB_---1LE_1RG1RA_1LA0LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_424_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RG_1LF1LE_1RD0LE_1LA0LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_424_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD0RG_1LE0LF_---1RF_1LA1LD_0LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_424_09 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0RG_1LE0RC_1LA0LC_0LB0LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_424_10 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD---_1LE1RD_1LF0LE_0RB0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD---_1RE1LD_1RF0RE_0LB0LG_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_424_11 : ~halts (TM_from_str "1RB1LG_0LC0RB_1RF1LD_1LE0LG_1RB---_1RB1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_424_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_---1LD_1LA0LD_1RF1RE_1LC0RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_---1RD_1RA0RD_1LF1LE_1RC0LA_1LB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_424_13 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LE0LD_1LA1RD_1RF1LE_0RD0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_424_14 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0LF_0LE---_0LC1RA_1RA1LA_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_424_15 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RB_0LE1RF_1LF1LA_---1LC_0LA1RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_424_16 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LC_1RE0RD_0LE1LF_0LG1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_424_17 : ~halts (TM_from_str "1RB1LG_1LC---_0LG1RD_1RE1LD_0RF0RE_0LB0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_424_18 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC0LC_1LB1RF_0RC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC0RC_1RB1LF_0LC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0;0] [1;1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_424_19 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RE0LD_0LC1LG_1LB1RF_1LE1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0LE0RD_0RC1RG_1RB1LF_1RE1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_424_20 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RE0LD_0LE1LF_1LA1RA_1LG---_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_424_21 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD1LB_1LA0LE_1RF0RB_0RB1RE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_424_22 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0RC_1LE0LG_1RF0LE_0RF0RB_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_424_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0LG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_424_24 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RD0LB_1RF1LE_1LD---_1RG0RG_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
