(* SBC7_11951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_00 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_01 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_02 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE0RB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_03 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_04 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE1LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_05 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE1LB_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_06 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1LF_0LE1LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11951_07 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD0RB_1RE1RA_0LA1RG_0LE0RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11951_08 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LB1LD_1LE---_1RF0LC_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1RB1RD_1RE---_1LF0RC_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11951_09 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC1RD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11951_10 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD1RA_0LE---_1RF0LF_0RC1RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11951_11 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11951_12 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD0LD_1LE0RA_1LC1LB_1RB---_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11951_13 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD1LE_0RE0LB_1LF0RF_0LC1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11951_14 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD1LE_0RE1LA_1LF0RF_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD1RE_0LE1RA_1RF0LF_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
