(* SBC7_6335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6335_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE1RD_0RG0RC_0LF0RB_1RF1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6335_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LF0LD_1LE---_0LB1LB_1RG0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RF0RD_1RE---_0RB1RB_1LG0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_6335_02 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LF0LD_1LE---_0LB1LG_1RG0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RF0RD_1RE---_0RB1RG_1LG0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6335_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LF0LD_1LE---_1LB0LG_1RG0LB_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RF0RD_1RE---_1RB0RG_1LG0RB_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6335_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LF0LD_1LE---_1LB1LB_1RG0LB_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RF0RD_1RE---_1RB1RB_1LG0RB_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_6335_05 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LF0LD_1LE---_1LB1LG_1RG0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RF0RD_1RE---_1RB1RG_1LG0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_6335_06 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RA0LD_1LE1LD_0LF1LB_1RD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LA0RD_1RE1RD_0RF1RB_1LD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6335_07 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RA0LD_1RE0LE_1LF1LB_0LG1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LA0RD_1LE0RE_1RF1RB_0RG1LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6335_08 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RA1LD_1LE1LG_0LB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LA1RD_1RE1RG_0RB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_6335_09 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RB1LD_1LE1LC_0RD0LG_---1RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LB1RD_1RE1RC_0LD0RG_---1LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_6335_10 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RB1LD_1LE1LC_1RA0LG_---1RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LB1RD_1RE1RC_1LA0RG_---1LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_6335_11 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RB1LD_1LE1LC_1RB0LG_---1RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LB1RD_1RE1RC_1LB0RG_---1LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6335_12 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RE0LD_0LB0LG_0LC0RB_1RA---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LE0RD_0RB0RG_0RC0LB_1LA---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6335_13 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RE0LD_0LB0LG_0LC0RF_1RA---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LE0RD_0RB0RG_0RC0LF_1LA---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6335_14 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RE0LD_0LB0LG_0LG1RD_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LE0RD_0RB0RG_0RG1LD_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
