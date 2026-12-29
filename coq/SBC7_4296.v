(* SBC7_4296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_00 : ~halts (TM_from_str "1RB0LG_0LC0RF_---1LD_0LE---_1LA0RA_1RE1RD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_---1RD_0RE---_1RA0LA_1LE1LD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4296_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LA0RD_1RE0LC_1LB1RB_0LG1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0RA0LD_1LE0RC_1RB1LB_0RG1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_4296_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LD0RD_1LE0RA_1LA0LD_---0RG_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0RD0LD_1RE0LA_1RA0RD_---0LG_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE1LD_0LE---_1LA0RA_1RE1RC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE1RD_0RE---_1RA0LA_1LE1LC_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_4296_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LE1LD_0LE---_1LA0RA_1RE1RC_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0RE1RD_0RE---_1RA0LA_1LE1LC_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LF1LD_0LE---_1LA0RA_1RE1RD_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0RF1RD_0RE---_1RA0LA_1LE1LD_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_0LG1LD_0LE---_1LA0RA_1RE1RC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0RG1RD_0RE---_1RA0LA_1LE1LC_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RB1LD_0LE---_1LA0RA_1RE1RD_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LB1RD_0RE---_1RA0LA_1LE1LD_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RC1LD_0LE---_1LA0RA_1RE1RD_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LC1RD_0RE---_1RA0LA_1LE1LD_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4296_09 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RD1RD_1LE---_1LA1LB_1RD1RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LD1LD_1RE---_1RA1RB_1LD1LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_10 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_0LE---_1LA0RA_1RE0RA_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_0RE---_1RA0LA_1LE0LA_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_4296_11 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_0LE---_1LA0RA_1RE1LC_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_0RE---_1RA0LA_1LE1RC_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_4296_12 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_0LE---_1LA0RA_1RE1LC_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_0RE---_1RA0LA_1LE1RC_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_13 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_0LE---_1LA0RA_1RE1RD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_0RE---_1RA0LA_1LE1LD_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_4296_14 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_0LE---_1LA0RA_1RE1RD_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_0RE---_1RA0LA_1LE1LD_1RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
