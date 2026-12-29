(* SBC7_4594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4594_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1RD_1LE1RG_0LF0LD_0RA0RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_4594_01 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1LD_0LE0LC_1LB0RA_1RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1LG_1RF1RD_0RE0RC_1RB0LA_1LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4594_02 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1RD_0RE---_0LC0LD_1RA1LE_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4594_03 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1RD_0RE---_0LC0LD_1RA1LE_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4594_04 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1RD_0RE---_0LC0LD_1RA1LE_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4594_05 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LF1RD_0RE---_0LC0LD_1RA1LE_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4594_06 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1RG_1LE1LG_0LF1LE_0RG0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_0RD1LG_1RE1RG_0RF1RE_0LG0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4594_07 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1RG_1LE1LG_0LF1LE_1RB0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_0RD1LG_1RE1RG_0RF1RE_1LB0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4594_08 : ~halts (TM_from_str "1RB0RA_0RC---_0RD0RC_1RE0LC_0LF1LA_1RD0LG_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4594_09 : ~halts (TM_from_str "1RB0RA_0RC---_0RD0RC_1RE0LG_0LF1LA_1RD0LG_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4594_10 : ~halts (TM_from_str "1RB0RA_0RC---_0RD0RC_1RE1RE_0LF1LA_1RD0LG_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4594_11 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RA_0LE0LG_1RB0LF_1LC0RA_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_1RD0LA_0RE0RG_1LB0RF_1RC0LA_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4594_12 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RA_0LE0LG_1RB0LF_1LC0RE_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_1RD0LA_0RE0RG_1LB0RF_1RC0LE_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4594_13 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RA_0LE0LG_1RB0LF_1LC1LB_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_1RD0LA_0RE0RG_1LB0RF_1RC1RB_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4594_14 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RA_0LE0LG_1RB0LF_1LC1LC_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC---_1RD0LA_0RE0RG_1LB0RF_1RC1RC_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.
