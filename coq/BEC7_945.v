(* BEC7_945.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 945) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_945_00 : ~halts (TM_from_str "1RB---_0LC0LB_1LD1LB_1LE---_1RF1LE_0RG0RF_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_945_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1RC0LE_1RF1LG_0RG0RB_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_945_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LD_0LE0LA_1LF0LG_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_945_03 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RF_1LE0RA_1LB1RE_1RD0RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LF_1RE0LA_1RB1LE_1LD0LG_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_945_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_0LG0LF_1LG1LF_0LD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_945_05 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LG_0LE1LD_1RA1LF_1LB0RC_1LC1LA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_945_06 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1LA_0LE0RA_1LF1LC_1LG1RG_0RC0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E A (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;1;0] [0;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_945_07 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RC_0LE0LD_1LA1LF_1LE1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LC_0RE0RD_1RA1RF_1RE1RA_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_945_08 : ~halts (TM_from_str "1RB---_0RC1LG_0LD0RG_0RE1LD_1RF0LC_1RC0RC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_0RD0LG_0LE1RD_1LF0RC_1LC0LC_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_945_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_0LF0LE_0RA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_0RF0RE_0LA1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_945_10 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RF_0LB1RC_1LF0LE_0RG0LE_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LF_0RB1LC_1RF0RE_0LG0RE_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_945_11 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0RE_1RF1LE_0LG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_945_12 : ~halts (TM_from_str "1RB---_1LC0LG_0RF1RD_1LE1RD_1LC0LE_1RA1RG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LF1LD_1RE1LD_1RC0RE_1LA1LG_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_945_13 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_1LE0LD_0RE1RF_0RG0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_1RE0RD_0LE1LF_0LG0RE_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_945_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB0LC_1LB0RF_1RA1RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_0RB0RC_1RB0LF_1LA1LG_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_945_15 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1RE1RG_0RB0LF_0LE1RA_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1LE1LG_0LB0RF_0RE1LA_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_945_16 : ~halts (TM_from_str "1RB---_1LC0RF_1LF0RD_0RC1RE_1RC0LG_1LA1LB_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_945_17 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0RB0LD_1RF0RF_1RA0RG_1LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0LB0RD_1LF0LF_1LA0LG_1RG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_945_18 : ~halts (TM_from_str "1RB---_1LC1RA_1RD0LC_1LE1LF_0LC0LB_1RG0RF_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LD0RC_1RE1RF_0RC0RB_1LG0LF_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_945_19 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RG_1RE0RF_1LD1RF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LG_1LE0LF_1RD1LF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_945_20 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB0LE_1RF1RF_1RG0LG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB0RE_1LF1LF_1LG0RG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_945_21 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0LB0RF_1RD0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0RB0LF_1LD0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_945_22 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RG0RF_1LE1RG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LG0LF_1RE1LG_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_945_23 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RG0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LG0RC_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_945_24 : ~halts (TM_from_str "1RB---_1LC1RE_1LG0LD_1LA0LF_1RB0RE_1LB0LG_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.
