(* BEC7_506.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 506) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=00 d1=01 *)
Lemma bec7_506_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0RD_0RC1LB_---1LA_0LG0LF_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat F C B [0;0] [1;1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_506_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LG_1RF---_1RB0LA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RG_1LF---_1LB0RA_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_506_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RE_1RF0LA_1RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LE_1LF0RA_1LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_506_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0RD_0RB1RD_1RD0LE_---1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0LD_0LB1LD_1LD0RE_---1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_506_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1RA0LC_0RA0RF_---1RD_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_506_05 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA0RG_1LF1RE_0LA0LF_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA0LG_1RF1LE_0RA0RF_0RC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_506_06 : ~halts (TM_from_str "1RB0RF_0LC0RC_0LE1RD_1LE1LG_1RF1LC_0RA0LD_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat C A B [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_506_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LD_1LG0RF_---1RC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RD_1RG0LF_---1LC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_506_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_506_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0LC0LG_0LA1LB_0RB---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE0RD_0RC0RG_0RA1RB_0LB---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_506_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LE1LD_0LB---_1RF1LB_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_506_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0RB_1LF0LG_1RD0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0LB_1RF0RG_1LD0LB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_506_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE1LG_1RD0RF_1RA---_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE1RG_1LD0LF_1LA---_0LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_506_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RA0LD_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LA0RD_0LG1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_506_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0LE_1LG---_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RE_1RG---_0LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_506_15 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0RG_1RA---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0LG_1LA---_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_506_16 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1LD0RA_---1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1RD0LA_---1LG_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_506_17 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1RF0RA_0LG1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1LF0LA_0RG1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_506_18 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_0RD1RE_0RA1LC_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD0RC_0LD1LE_0LA1RC_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_506_19 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0RB_1LE0RG_1LF1RE_1LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RC_0LD0LB_1RE0LG_1RF1LE_1RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_506_20 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RE_1RE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LE_1LE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_506_21 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0RF_1LE1RG_0LA0LB_---1RA_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD0LF_1RE1LG_0RA0RB_---1LA_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_506_22 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RE_1LB---_0RF1RE_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1LE_1RB---_0LF1LE_0RB0LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_506_23 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RB_0LD1LE_0LF1RF_1RA0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LB_0RD1RE_0RF1LF_1LA0LC_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_506_24 : ~halts (TM_from_str "1RB0RG_0RC1LG_1RD---_1LE0RD_0LE0LF_1RA1LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RG_1LD---_1RE0LD_0RE0RF_1LA1RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
