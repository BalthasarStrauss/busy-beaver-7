(* BEC7_181.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 181) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_181_00 : ~halts (TM_from_str "1RB1LG_0RC1LC_0LD1RF_1RE---_0LC0LF_0LA0RF_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G F C [1;0] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_181_01 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0RC_1RE---_1RF1RC_1RG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0LC_1LE---_1LF1LC_1LG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_181_02 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD---_1LA1RA_1RF0RD_0LA0RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD---_1RA1LA_1LF0LD_0RA0LG_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_181_03 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1LC_1RE0RD_0LF1LB_0LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_181_04 : ~halts (TM_from_str "1RB1LG_1LC---_0RF1RD_0RB1RE_1RD0RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LF1LD_0LB1LE_1LD0LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LC1LD_1RD1RE_0RF0RB_1LA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RC1RD_1LD1LE_0LF0LB_1RA1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_181_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LF1LA_1RF0RE_1LA0RE_0LA0LB_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_07 : ~halts (TM_from_str "1RB1LG_1LC1LB_0LD1RB_1RE0LD_0RE0RF_1LA1RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_08 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RD0RC_1LA1RD_0LF1LE_1RC1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_09 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0LD_1LE1LD_1RF0LE_0RF0RB_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_181_10 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD0RC_0LE1LF_1LD0LF_0LA0LB_0RC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_181_11 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD1LC_0LB0RD_---0RF_0LG1LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_12 : ~halts (TM_from_str "1RB1LG_1RC1RD_1RD1RC_0RE0RC_1LF0RE_0LF0LA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_1LD1LC_0LE0LC_1RF0LE_0RF0RA_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_13 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RC_0LD0LE_1RF1LE_1RG0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LC_0RD0RE_1LF1RE_1LG0LG_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_181_14 : ~halts (TM_from_str "1RB1RA_0RC1LG_1RD0RA_1LE1RD_0LF0LE_0RA0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RG_1LD0LA_1RE1LD_0RF0RE_0LA0RD_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_181_15 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RE1LD_1RE0LF_1LC0RA_0LG0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0LE1RD_1LE0RF_1RC0LA_0RG0RD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_181_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1LB0RF_1RG1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1RB0LF_1LG1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_181_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1LB1RF_1RA1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1RB1LF_1LA1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_181_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_0LF1RF_0LC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_0RF1LF_0RC1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_181_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RD1RF_0RG1RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RB_1LD1LF_0LG1LC_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_181_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_0LE1LB_1LC0LD_1RG0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_0RE1RB_1RC0RD_1LG0RF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_21 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0RE1LG_1RF---_1RD1LG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0LE1RG_1LF---_1LD1RG_1RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RC1RF_1RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LC1LF_1LG0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_181_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG1LC_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_181_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RA1LD_1LE0LD_0RF0LD_1RG1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0LA1RD_1RE0RD_0LF0RD_1LG1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.
