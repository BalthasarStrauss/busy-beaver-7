(* BEC7_1316.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1316) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1316_00 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD1LC_0LE1LF_0LF---_1LG0LE_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1316_01 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF1LA_1RD0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF1RA_1LD0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1316_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_1RE0LC_0RF1LD_1RG---_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_1LE0RC_0LF1RD_1LG---_0LE1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D C [1] [0] [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1316_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE1LC_0RF---_1RG0RA_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE1RC_0LF---_1LG0LA_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1316_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LE1LF_0RB---_1RG0LD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RE1RF_0LB---_1LG0RD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1316_05 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_0RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1316_06 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RC_0LE1LD_1RB0LF_1LG0LA_0LB---") c0.
Proof. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1316_07 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1316_08 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1316_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_0RB1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_0LB1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1316_10 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RE0LD_1LC0LC_1LG1RF_1RA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_0LE0RD_1RC0RC_1RG1LF_1LA0LB_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1316_11 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_1LE0LD_1RF1LG_1RG1RF_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_1RE0RD_1LF1RG_1LG1LF_1RE1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1316_12 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RB_1RF0LE_0LD1LE_1LF1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1RF1LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1316_13 : ~halts (TM_from_str "1RB0RC_1RC1RC_0LD0RA_0LF1LE_---1LC_1LG0LF_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1316_14 : ~halts (TM_from_str "1RB0RD_0RC0LB_0LD1RE_1LB1RG_1RF---_1LA0RB_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RB_0RD1LE_1RB1LG_1LF---_1RA0LB_1LD0RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1316_15 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_1LE0RE_1RF1RB_---0RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_1RE0LE_1LF1LB_---0LA_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1316_16 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA1LB_1LE1RD_1LA0LE_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA1RB_1RE1LD_1RA0RE_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1316_17 : ~halts (TM_from_str "1RB0RE_0LC---_0LD0LC_1LE0RG_0RF0RG_1RA1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_0RD0RC_1RE0LG_0LF0LG_1LA1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1316_18 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RC0RF_---1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_---1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1316_19 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RF0RF_1RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LF0LF_1LG1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1316_20 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LC---_1LG1RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RC---_1RG1LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1316_21 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RG_1RC---_1LF1RE_0LA0LF_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LG_1LC---_1RF1LE_0RA0RF_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1316_22 : ~halts (TM_from_str "1RB0RE_1LC---_1RD1LC_1RG1RA_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LD1RC_1LG1LA_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1316_23 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LC0LD_1RA1LD_0LF1RE_1RF0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RC0RD_1LA1RD_0RF1LE_1LF0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1316_24 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC1LC_1RF0RG_0RA1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC1RC_1LF0LG_0LA1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.
