(* SBC7_10146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10146_00 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD0LB_0RE0LE_1RF1LA_1LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RD0RB_0LE0RE_1LF1RA_1RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10146_01 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD0LB_0RE0LE_1RF1LA_1LC0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RD0RB_0LE0RE_1LF1RA_1RC0LD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10146_02 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LD0LB_0RE0LE_1RF1LA_1LC0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RD0RB_0LE0RE_1LF1RA_1RC0LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10146_03 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LF1LA_1LE0RA_1LF0LC_0RC0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RF1RA_1RE0LA_1RF0RC_0LC0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10146_04 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LF1LA_1LE0RA_1LF0LC_1RB0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1RF1RA_1RE0LA_1RF0RC_1LB0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10146_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LF1RD_1RE---_1LF0RA_1RB0LA_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10146_06 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_0RE1LG_1LF0RC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1LB1RA_0LE1RG_1RF0LC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10146_07 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_0RE1LG_1LF0RC_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1LB1RA_0LE1RG_1RF0LC_0RA0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10146_08 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_0RE1LG_1LF0RC_0LC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1LB1RA_0LE1RG_1RF0LC_0RC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10146_09 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_0RE1LG_1LF0RC_0LC0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1LB1RA_0LE1RG_1RF0LC_0RC0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10146_10 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_0RE1RF_1LF0RC_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LD_1LB1RA_0LE1LF_1RF0LC_0RA0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10146_11 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_1RE---_1LF0RF_0RB0LA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10146_12 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_1RE---_1LF0RF_0RB0LC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10146_13 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1LA_1RE---_1LF0RF_0RB0LF_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10146_14 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RB1RD_1RE---_1LF0RC_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
