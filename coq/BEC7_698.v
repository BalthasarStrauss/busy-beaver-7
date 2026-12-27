(* BEC7_698.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 698) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=00 d1=1 *)
Lemma bec7_698_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0LE0RG_0LE0LA_1LE0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0RE0LG_0RE0RA_1RE0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_698_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0RG_0LE0LA_1LE0RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0LG_0RE0RA_1RE0LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_698_02 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LE0LD_1LB1LB_1RF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_698_03 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1RA_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1LA_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_698_04 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RA0LD_1LE1RG_0RA0LE_1RG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_1LA0RD_1RE1LG_0LA0RE_1LG---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_698_05 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LD0RC_1LA0RE_0RD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LD_1RD0LC_1RA0LE_0LD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_698_06 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1LF_1LE1RD_0LE0LA_0RG1RA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0LD1RF_1RE1LD_0RE0RA_0LG1LA_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_698_07 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RC_0RA0LE_1RA1LE_1LF0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_698_08 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LC1LD_1LA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_698_09 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RC_0LB1RA_1LF1RA_0LG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_698_10 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD1LB_1LE1RD_0LE0LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0LD1RB_1RE1LD_0RE0RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_698_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0RB_1LA1LE_---1RB_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0LB_1RA1RE_---1LB_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_698_12 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RA0RE_1LF1RE_1LD0LF_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LC_1LA0LE_1RF1LE_1RD0RF_0LC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=0 d1=01 *)
Lemma bec7_698_13 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RD_0RE0LC_1LF0RA_1LD1LA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LD_0LE0RC_1RF0LA_1RD1RA_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_698_14 : ~halts (TM_from_str "1RB1RG_0LC---_1RD1LC_1RF0LE_0LD1LD_0RF1RG_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_698_15 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LG_1LE1RC_0RF0LE_1LD1RA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RG_1RE1LC_0LF0RE_1RD1LA_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_698_16 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1LF_1LB1LC_1RA0LC_1RA---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1RF_1RB1RC_1LA0RC_1LA---_0LB0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_698_17 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD---_0LD1LA_0RF1RC_0LE1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD---_0RD1RA_0LF1LC_0RE1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_698_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1RG_1LB1RF_1LE1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1LG_1RB1LF_1RE1LC_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_698_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC1LB_0RF---_1RB1RA_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC1RB_0LF---_1LB1LA_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_698_20 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RD0LC_0LE1RF_1LC1RA_0RA0RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0LD0RC_0RE1LF_1RC1LA_0LA0LE_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_698_21 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0RD_---1LB_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_0LE0LD_---1RB_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_698_22 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RG_1LE1RD_0RF0LE_1LD1RC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LG_1RE1LD_0LF0RE_1RD1LC_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_698_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RE0LD_1LC1RF_---0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0LE0RD_1RC1LF_---0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_698_24 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD---_1LE1RD_1RA1RF_1LG0RF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LD_1LD---_1RE1LD_1LA1LF_1RG0LF_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
