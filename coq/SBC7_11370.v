(* SBC7_11370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11370_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB1RE_1LB0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB1LE_1RB0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11370_01 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB1RE_1LB0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB1LE_1RB0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11370_02 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0RE---_1RF1RE_0RC1RG_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11370_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0RE---_1RF1RE_0RC1RG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11370_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0RE---_1RF1RE_0RC1RG_1LG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11370_05 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0RE---_1RF1RE_0RC1RG_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11370_06 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE---_0LF0RC_0RC1RG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11370_07 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE---_0RC0RC_0RC1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11370_08 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE---_0RC0RC_0RC1RG_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11370_09 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE---_0RC0RC_0RF1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11370_10 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE0RG_0RC0RC_0RC1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11370_11 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE0RG_1LC0RC_1RC1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11370_12 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_1RE1RF_0LD0RC_0RC1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11370_13 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0RD_1RG0LE_1LF---_0RC0LB_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11370_14 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0RD_1RG1LE_1RF---_0RC0LB_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
