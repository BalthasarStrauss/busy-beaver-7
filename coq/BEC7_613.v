(* BEC7_613.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 613) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_613_00 : ~halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LA0LG_1RF1LA_0RA0RF_0RF0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_613_01 : ~halts (TM_from_str "1RB---_0LC1RD_0RC0RD_1LE1LG_0LF1RE_1LA1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_613_02 : ~halts (TM_from_str "1RB---_0LC1RE_1LA0LD_0RC1RF_1RB0RE_1LG0LF_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F E B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_613_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0LF_1LB0LA_1RC1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_613_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RB_1RE0LE_1LF0RA_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LB_1LE0RE_1RF0LA_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_613_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RA_1RE0RG_1LF0RF_1RB1LB_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LA_1LE0LG_1RF0LF_1LB1RB_0LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_613_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RD_0LE1RA_0RG0LF_0LG1LF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_613_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1RA0RF_1LD1RC_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1LA0LF_1RD1LC_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_613_08 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RD1RE_1LF0RE_1LG0LA_0LB1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_613_09 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1LA1LG_1LB1RF_0RF1RE_0LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_613_10 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1RC_1LE0RG_1LF1LA_0RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LD1LC_1RE0LG_1RF1RA_0LE0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_613_11 : ~halts (TM_from_str "1RB---_1LC0RA_0RB1LD_1RC1RE_1LF1RE_0LG0LF_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LB1RD_1LC1LE_1RF1LE_0RG0RF_0LD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_613_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_0RE0LG_0LF---_1RA0RA_0LE0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_613_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0LG_1RF1RC_0RA0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RC0RG_1LF1LC_0LA0LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_613_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1RC_0RE0LD_1RF1LG_0LB1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD1LC_0LE0RD_1LF1RG_0RB1LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_613_15 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LB0LD_0LG1RF_0RE0RF_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_613_16 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE0LG_1RD1LF_1RG0RB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE0RG_1LD1RF_1LG0LB_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_613_17 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1RE0LA_1LD0RF_1RE0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1LE0RA_1RD0LF_1LE0LG_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_613_18 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LB_1RA1RF_0RG0RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RB_1LA1LF_0LG0LD_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_613_19 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RG_0LE0RG_1LF0LE_1LC1LE_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LG_0RE0LG_1RF0RE_1RC1RE_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_613_20 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_0RE0LD_1RF0LB_0LE0RA_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_0LE0RD_1LF0RB_0RE0LA_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_613_21 : ~halts (TM_from_str "1RB---_1RC0RA_1LC1RD_0RB1RE_1LF1RE_1LG0LF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RC1LD_0LB1LE_1RF1LE_1RG0RF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_613_22 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RB_1LE0RD_0LE1LF_1LG1RB_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LB_1RE0LD_0RE1RF_1RG1LB_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_613_23 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_0RF0LE_0LD1RG_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_0LF0RE_0RD1LG_0LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_613_24 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RG_0LF0LE_1LD1LC_0LG1LF_1RA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
