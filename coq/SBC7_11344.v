(* SBC7_11344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11344_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD0LC_0LE0RA_1LG1LF_1LD0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD0RC_0RE0LA_1RG1RF_1RD0RA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11344_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD0LC_0LE0RA_1LG1LF_1LD0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD0RC_0RE0LA_1RG1RF_1RD0RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11344_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD0LC_0LE0RA_1LG1LF_1LD0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD0RC_0RE0LA_1RG1RF_1RD0RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11344_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD0LC_0LE0RA_1LG1LF_1LD0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD0RC_0RE0LA_1RG1RF_1RD0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11344_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD0LC_0LE0RA_1LG1LF_1LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD0RC_0RE0LA_1RG1RF_1RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11344_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC---_1RF1LE_0RA1RG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11344_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC0RB_0LF1LE_1RF1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11344_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC0RB_0LF1LE_1RG---_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11344_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC0RB_0LF1LE_1RG---_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11344_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC0RB_1LF1LE_1RG---_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11344_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC0RB_1RA1LF_0LG1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11344_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RF1LD_0LE0RC_1LC0LG_0RA0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11344_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RF1LD_0LE0RC_1LC0LG_0RA0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11344_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RF1LD_0LE0RC_1LC0LG_1RA0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11344_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RF1LD_0LE0RC_1LC0LG_1RA0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
