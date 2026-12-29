(* SBC7_3783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3783_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LF1RD_1RE---_1LF1RC_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RF1LD_1LE---_1RF1LC_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_3783_01 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD0RC_1LE0RB_1RC0LF_1LD0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_3783_02 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD0RC_1LE0RB_1RC0LF_1LD1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3783_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD1LB_0RE1LG_1LB1RC_0LD0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3783_04 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD1LB_0RE1LG_1LB1RC_1RB0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3783_05 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1LD_1LB1LC_0RD0LF_0LG0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1RD_1RB1RC_0LD0RF_0RG0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3783_06 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1LD_1LB1RE_0RD0LF_0LG0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1RD_1RB1LE_0LD0RF_0RG0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3783_07 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1LD_1LB1RE_0RD1LF_0LB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1RD_1RB1LE_0LD1RF_0RB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3783_08 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1LD_1LB1RE_0RD1LF_0LG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1RD_1RB1LE_0LD1RF_0RG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3783_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RE1RD_1RC---_1LA0RG_1LA1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1LE1LD_1LC---_1RA0LG_1RA1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3783_10 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LD0LE_1LA1RG_1LE0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RD0RE_1RA1LG_1RE0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3783_11 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LD0LE_1LA1RG_1LE0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RD0RE_1RA1LG_1RE0LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3783_12 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3783_13 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3783_14 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LE0LG_1RB1LC_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RE0RG_1LB1RC_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
