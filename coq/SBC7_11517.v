(* SBC7_11517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_11517_00 : ~halts (TM_from_str "1RB1RE_0LC0LF_0LG1LD_1RA0RF_1RF0LB_0RD1LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11517_01 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RE1RD_0RE---_1LF1RA_0LA0RG_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11517_02 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LD0RB_0RE---_1RF0RE_0LG0RA_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1RD0LB_0LE---_1LF0LE_0RG0LA_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11517_03 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LD1LC_1RE1LB_1LC0RA_0LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1RD1RC_1LE1RB_1RC0LA_0RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11517_04 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LD1LD_0RE---_1RF0RE_0LG0RA_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1RD1RD_0LE---_1LF0LE_0RG0LA_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11517_05 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RB1LD_0RE---_1RF0RE_0LG0RA_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LB1RD_0LE---_1LF0LE_0RG0LA_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11517_06 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RB1RD_0RE---_1LF1RC_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11517_07 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RD1LB_0LE---_0RG1RF_0RA0LB_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11517_08 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RD1LB_0RA0LG_0RF---_1RC0RD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11517_09 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RD1LB_0RA0LG_1LA0RF_1RC0RD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_11517_10 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RD1LB_1RA0RG_0RD---_0LC1LF_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11517_11 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RD1LB_1RA0RG_0RD---_0LC1LF_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11517_12 : ~halts (TM_from_str "1RB1RE_0LC0LG_---0RD_1LE1RB_0LF0RB_1RA1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_---0LD_1RE1LB_0RF0LB_1LA1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11517_13 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD0RD_1RE0RA_1LF0RD_1LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_0LD0LD_1LE0LA_1RF0LD_1RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11517_14 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD0RB_0RE---_1RF0RE_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD0LB_0LE---_1LF0LE_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
