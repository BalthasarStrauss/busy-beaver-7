(* SBC7_5597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5597_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_---1RA_1LE1RA_1LF0RA_1LG0LD_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5597_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LE1RA_1LC0RA_1RB0LF_1LG---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RE1LA_1RC0LA_1LB0RF_1RG---_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5597_02 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LE1RA_1LC0RA_1RB0LF_1LG---_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RE1LA_1RC0LA_1LB0RF_1RG---_1RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5597_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LE1RA_1LC0RA_1RB0LF_1LG---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RE1LA_1RC0LA_1LB0RF_1RG---_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5597_04 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LE1RA_1LC0RA_1RD0LF_1LG---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RE1LA_1RC0LA_1LD0RF_1RG---_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5597_05 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LE1RA_1LC0RA_1RD0LF_1LG---_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RE1LA_1RC0LA_1LD0RF_1RG---_1RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5597_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LE1RA_1LC0RA_1RD0LF_1LG---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RE1LA_1RC0LA_1LD0RF_1RG---_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5597_07 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LF1RA_1LE0RA_1LB0LG_1RB0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RF1LA_1RE0LA_1RB0RG_1LB0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5597_08 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LF1RA_1LE0RA_1LB0LG_1RG0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RF1LA_1RE0LA_1RB0RG_1LG0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5597_09 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LF1RA_1LE0RA_1LB1LG_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_0RF1LA_1RE0LA_1RB1RG_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5597_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_0LE1RD_1LF0RF_1RG---_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_0RE1LD_1RF0LF_1LG---_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5597_11 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE0RG_1LF0LB_1RA---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE0LG_1RF0RB_1LA---_1LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5597_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LE0RA_1LC0RF_1RA1RB_1RG0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5597_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LE0RA_1LC0RF_1RA1RB_1RG0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5597_14 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LE0RA_1LC0RF_1RA1RB_1RG1LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.
