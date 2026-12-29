(* SBC7_4494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4494_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_---1LD_0RE0LF_1RG1LA_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4494_01 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LC1LA_1LE0RD_1LF0RB_0LE0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0RC1RA_1RE0LD_1RF0LB_0RE0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4494_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE0LD_1RC0RG_1RF1LC_0RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4494_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE0RD_0RF0LB_1RF0LA_1RG---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_4494_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE1RD_1RB0RB_0RF1LF_1LE0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0RE1LD_1LB0LB_0LF1RF_1RE0RA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_4494_05 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE1RD_1RB0RB_1RD1LF_1LE0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0RE1LD_1LB0LB_1LD1RF_1RE0RA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4494_06 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LF0RB_1RE0LG_0RB0RA_1LA0LG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4494_07 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LF0RB_1RE1RC_0RB0RA_1LA0LG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_4494_08 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LF0RB_1RE1RC_1LD0RA_1LA0LG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_4494_09 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LG0LD_0RE1LE_0LF0RA_1RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4494_10 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LG0LD_1LE0LB_1RB0RF_0RB1RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4494_11 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE---_1LF0RF_0RG0LB_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE---_1RF0LF_0LG0RB_0RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4494_12 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE---_1RF0RC_0LF1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE---_1LF0LC_0RF1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4494_13 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE1LC_1LF0RC_0RF1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE1RC_1RF0LC_0LF1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4494_14 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE1LC_1LF0RC_1RB1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE1RC_1RF0LC_1LB1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
