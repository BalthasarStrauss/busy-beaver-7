(* SBC7_14992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14992_00 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LE_1LB0LA_1LF---_0RD0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RE_1RB0RA_1RF---_0LD0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14992_01 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LE_1LC0RG_0LF1RB_0RD0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14992_02 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LF_0LE0RG_1LC1RE_0RD1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14992_03 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB0RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB0LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14992_04 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14992_05 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14992_06 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0RB_1LB1RA_0LA0LG_1LA---_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14992_07 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0RG_0LB1RF_1RD1LE_1RA1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14992_08 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD1LC_1LB0RG_0LF1RB_0RD0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14992_09 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD1LE_1LC1RA_1RF1RG_---0LG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14992_10 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD1RG_0LB1RF_1RD1LE_1RA1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14992_11 : ~halts (TM_from_str "1RB0RF_0RC0LF_0LD1RA_1RE0LD_1LE0LA_0LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14992_12 : ~halts (TM_from_str "1RB0RF_0RC0LF_0RD---_0LE1LA_1LF1RA_1RG1LD_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14992_13 : ~halts (TM_from_str "1RB0RF_0RC0LF_0RD0LA_1LE1RB_0LF---_1LG1LE_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14992_14 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD0LA_0RD1RE_1LB0RG_1LC---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
