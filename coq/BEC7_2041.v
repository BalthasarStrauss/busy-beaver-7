(* BEC7_2041.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2041) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2041_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA1LF_1RD0RG_1LB0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA1RF_1LD0LG_1RB0RE_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2041_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_0RE0LB_1RF0LC_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_0LE0RB_1LF0RC_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LG_1RA1RF_0RA---_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RG_1LA1LF_0LA---_1LG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2041_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD1RC_0RB0LD_0RB0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD1LC_0LB0RD_0LB0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2041_04 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LG_1RA1LD_1RF1RE_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RG_1LA1RD_1LF1LE_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_2041_05 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0RA_1LE1RC_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD0LA_1RE1LC_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_06 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RE0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LE0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2041_07 : ~halts (TM_from_str "1RB0RF_0LC1LB_1LE1LD_0LB---_1LF1RB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_2041_08 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LD0LD_1LE1RG_1LA1LE_1LB0RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_1LE1RD_0RC0LE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_1RE1LD_0LC0RE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=100 *)
Lemma bec7_2041_10 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RA_1LB0LB_1LD1RD_0RG0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD1LA_1RB0RB_1RD1LD_0LG0LC_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C E (@nil Sym) (@nil Sym) [1;0;1] [1;0;0] [0;1;1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_11 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_0RE0LA_1LD1RA_0RG---_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_0LE0RA_1RD1LA_0LG---_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2041_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_1RE0RB_0RG1RB_0LF1LB_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2041_13 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1RC_0RB0LD_1RF0RB_---0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1LC_0LB0RD_1LF0LB_---0LG_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2041_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE0LD_1LB1LG_0LC0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE0RD_1RB1RG_0RC0LC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2041_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_0RA1RE_1LG1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_0LA1LE_1RG1LF_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=01 *)
Lemma bec7_2041_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LB1RD_1RC1LE_1LD0LE_1RA0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RB1LD_1LC1RE_1RD0RE_1LA0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A E D [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2041_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LD_1RB0RE_0LC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RD_1LB0LE_0RC0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2041_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RB0LD_1LE0LC_1LB1LC_1RB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LB0RD_1RE0RC_1RB1RC_1LB0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_0LB1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_0RB1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0LF_1RA1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RF_1LA1LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2041_21 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1LE0LG_0RA1RA_1RA1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1RE0RG_0LA1LA_1LA1LE_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_22 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RD1LE_0RC0RF_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LD1RE_0LC0LF_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2041_23 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LA1RD_1RC1RE_0RC---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LC_1RA1LD_1LC1LE_0LC---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2041_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LA0RA_1RG1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RA0LA_1LG1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
