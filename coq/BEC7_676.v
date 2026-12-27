(* BEC7_676.v — 22 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 676) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_676_00 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1RC_1LE0RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LD1LC_1RE0LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_676_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RG1LD_1RB0LD_1RF0RA_1RA1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1LG1RD_1LB0RD_1LF0LA_1LA1LC_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_676_02 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE---_1RB0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE---_1LB0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_676_03 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_0LE0LA_1LF0RG_1RB1LE_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_676_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE---_1LG1LF_0RB0RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE---_1RG1RF_0LB0LG_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C F [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_676_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RF_1RA1RF_0RD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_676_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RD0LC_0RE1RD_1LB1RA_1LB0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_1LD0RC_0LE1LD_1RB1LA_1RB0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_676_07 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RE_0RE1LD_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LE_0LE1RD_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_676_08 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_0LE0LD_0RF1RC_1RG0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_0RE0RD_0LF1LC_1LG0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_676_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RC_1LE0LD_0RA0RD_0RG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LC_1RE0RD_0LA0LD_0LG---_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_676_10 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LE_0RE0LD_0LF1RA_0RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RE_0LE0RD_0RF1LA_0LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_676_11 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD1LC_0LE0RD_0RB0LA_1LB0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_676_12 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RC_0LB1RB_1LF1RA_0LG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_676_13 : ~halts (TM_from_str "1RB1RF_1RC1RF_1RD0RG_1LE---_0LE0LA_1LE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1LD0LG_1RE---_0RE0RA_1RE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_676_14 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1RD_0RC0RG_1LF1RE_0RC0LF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RE1LD_0LC0LG_1RF1LE_0LC0RF_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_676_15 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD0RA_0RE0LF_1RA1RC_0LD0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD0LA_0LE0RF_1LA1LC_0RD0RC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_676_16 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD0LB_0RE0RA_0RF1RE_1LB0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RC_1RD0RB_0LE0LA_0LF1LE_1RB0LE_---0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_676_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA0LA_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA0RA_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_676_18 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LC1LD_1RD1RE_0LA1LF_1LC0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RC1RD_1LD1LE_0RA1RF_1RC0LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_676_19 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RE0RB_0RF0RA_1LD1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LE0LB_0LF0LA_1RD1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_676_20 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RG_0RE0LD_1LF1RC_1LD1RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LG_0LE0RD_1RF1LC_1RD1LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_676_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RE0LD_0LC1RF_0RB---_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LC_0LE0RD_0RC1LF_0LB---_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
