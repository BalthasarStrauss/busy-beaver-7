(* BEC7_1463.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1463) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1463_00 : ~halts (TM_from_str "1RB1LF_1LC1LF_1RD0RD_1LE1RC_1LA0LE_1LB1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_1LD0LD_1RE1LC_1RA0RE_1RB1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1463_01 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RB0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LB0LB_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1463_02 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RA_1RE1RD_1LA0RG_1RE0LF_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LA_1LE1LD_1RA0LG_1LE0RF_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1463_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1LE_0LG1LE_0LF1LA_0LD---_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1463_04 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RC_0LE1LG_---1LA_0LA1LF_0LD1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1463_05 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LC1LD_1RE0LD_0RE1RF_1LB0RF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1463_06 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF0LD_0LE---_0RB0RE_1LA1LF_0LC0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat F E B [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1463_07 : ~halts (TM_from_str "1RB1LG_0RC0LG_0LD1RC_1LE0RB_1LB0LF_0RC---_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1463_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD1RC_1LD0LE_0LF1LE_1LA0LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1463_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RB_0LE---_1RF0LF_0LG1LC_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1463_10 : ~halts (TM_from_str "1RB1LG_0RC1LC_1RD1LF_0LE0RD_1RC1LA_1LC0LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1463_11 : ~halts (TM_from_str "1RB1LG_1LC---_0LG1LD_1RE1LD_0RF0RE_0LB0RC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1463_12 : ~halts (TM_from_str "1RB1LG_1LC---_1RD1LC_1LE0RD_1RF0LG_0LD0RF_0LA0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1463_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_0LC1RD_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1463_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_1LA1LE_0LF0RD_1LD0LF_1LC---") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1463_15 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD---_1RE0RC_1LF0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD---_1LE0LC_1RF0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1463_16 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_1LF1LE_0LG0RB_0RE1RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1463_17 : ~halts (TM_from_str "1RB1RA_0LC0LG_0RD0RB_1LE0RG_1LF---_1LC0LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_0LD0LB_1RE0LG_1RF---_1RC0RF_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1463_18 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LF_1RG1LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RF_1LG1RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1463_19 : ~halts (TM_from_str "1RB1RA_1LC---_1LE0RD_0RC1RC_0LE1LF_1LG0RE_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RE0LD_0LC1LC_0RE1RF_1RG0LE_1LA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1463_20 : ~halts (TM_from_str "1RB1RA_1LC---_1LE1RD_1RC0RD_1LF0LE_0RA1LG_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RE1LD_1LC0LD_1RF0RE_0LA1RG_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1463_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RF1RF_1RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1LF1LF_1LG---_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1463_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0RB1RF_0LC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0LB1LF_0RC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1463_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1LA1RF_1RG1RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1RA1LF_1LG1LC_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1463_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_0RG---_1LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LF1LG_0LG---_1RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
