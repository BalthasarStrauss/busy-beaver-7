(* SBC7_9681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9681_00 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD0RB_0RE---_1LF1RA_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9681_01 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9681_02 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9681_03 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9681_04 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9681_05 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9681_06 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9681_07 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RG_1RA1RC_0RA1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9681_08 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RD1LB_0RE0RG_1RA1RC_0RE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9681_09 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RF1RD_0RE---_1LF1RA_0LA0RG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9681_10 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RG1LD_0LE1LF_1RA---_0LG0RC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RF_1LG1RD_0RE1RF_1LA---_0RG0LC_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9681_11 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA0RD_1RE1LB_1LA0RA_0LG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA0LD_1LE1RB_1RA0LA_0RG---_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9681_12 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA0RD_1RE1LB_1LA0RA_0LG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA0LD_1LE1RB_1RA0LA_0RG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9681_13 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA0RD_1RE1LB_1LA0RA_0LG---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA0LD_1LE1RB_1RA0LA_0RG---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9681_14 : ~halts (TM_from_str "1RB1LF_0LC0LG_0LA0RD_1RE1LB_1LA0RA_1RD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0RG_0RA0LD_1LE1RB_1RA0LA_1LD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
