(* BEC7_1574.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1574) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1574_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RC_0LE0LD_1RF0RC_0LA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LC_0RE0RD_1LF0LC_0RA---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1574_01 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RA1LD_1LC0LD_0RG1RF_0RG---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_0LA1RD_1RC0RD_0LG1LF_0LG---_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_1574_02 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LD1LD_0LE0LD_0RF1LB_0RF1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RG_0RD1RD_0RE0RD_0LF1RB_0LF1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D E [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1574_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LD_0RA1RF_1LA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RD_0LA1LF_1RA1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1574_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1RG0RF_1RE1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1LG0LF_1LE1RF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1574_05 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0RD_1RE1RD_0RF---_1LG0RE_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0LD_1LE1LD_0LF---_1RG0LE_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1574_06 : ~halts (TM_from_str "1RB1RA_1LC1LD_0LE1LD_1LE0RG_1RF0LC_---1RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RD_0RE1RD_1RE0LG_1LF0RC_---1LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=00 d1=11 *)
Lemma bec7_1574_07 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RF1LD_0LE0LD_0LC0RC_0RA---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LG_0LF1RD_0RE0RD_0RC0LC_0LA---_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_1574_08 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LC1LD_0LE1LG_1RF0LD_0RF0RC_---0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1574_09 : ~halts (TM_from_str "1RB1RB_0RC0RF_1LD1RC_0LD1LE_1RA1RG_0LB---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LF_1RD1LC_0RD1RE_1LA1LG_0RB---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1574_10 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1RC_0RB0LD_1RA0RF_1RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1LC_0LB0RD_1LA0LF_1LE0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1574_11 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LA0LC_1RE1RA_0LF0RG_1LC1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LD_1RA0RC_1LE1LA_0RF0LG_1RC1RF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B C (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1574_12 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD1RC_1RB0RF_1LA---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD1LC_1LB0LF_1RA---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1574_13 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_0RA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1574_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_0LC1LF_1RB0RG_1LB---_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_0RC1RF_1LB0LG_1RB---_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1574_15 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0LF_1LB0RE_0RD0LA_1LC1LG_---1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1574_16 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA0LG_1LE0RE_0RF1RE_1LB0RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA0RG_1RE0LE_0LF1LE_1RB0LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1574_17 : ~halts (TM_from_str "1RB1RD_0RC1RG_0LD1RF_1LE0RA_1LF1RE_1LB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LG_0RD1LF_1RE0LA_1RF1LE_1RB0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1574_18 : ~halts (TM_from_str "1RB1RD_1LC---_0RC1LD_1RA1RE_1LE0LF_0LG1LE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1574_19 : ~halts (TM_from_str "1RB1RD_1LC---_0RF1RA_1LE1RD_1LC0LE_0RG1RC_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_0LF1LA_1RE1LD_1RC0RE_0LG1LC_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1574_20 : ~halts (TM_from_str "1RB1RD_1LC---_1RE0RA_0RC0RD_1LF1RE_0LG0LF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC---_1LE0LA_0LC0LD_1RF1LE_0RG0RF_1LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1574_21 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RG0RE_1RF0RE_1LB1RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LG0LE_1LF0LE_1RB1LE_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1574_22 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LC1LD_1RE1RF_---1LA_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0RC1RD_1LE1LF_---1RA_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1111 *)
Lemma bec7_1574_23 : ~halts (TM_from_str "1RB1RD_1RC0LE_0RD1RB_1LE1RF_1LB1LD_---0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0LD1LB_1RE1LF_1RB1RD_---0LG_1LE0LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [1;0;1;1] [1;1;1;1] [0;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1574_24 : ~halts (TM_from_str "1RB1RD_1RC0RD_0RD---_1LE1RD_1RA0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LD_0LD---_1RE1LD_1LA0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
