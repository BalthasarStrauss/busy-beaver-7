(* SBC7_20040.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20040) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20040_00 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0LF_1RE1RG_0LC---_1LC1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20040_01 : ~halts (TM_from_str "1RB1RB_0RC1LC_0RD0RA_1LE1LG_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RC_0LD0LA_1RE1RG_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20040_02 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LD0RA_0LE0LF_1LA0LE_0RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RD_1RD0LA_0RE0RF_1RA0RE_0LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20040_03 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LD0RA_0LE0LF_1LA0LE_1RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RD_1RD0LA_0RE0RF_1RA0RE_1LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20040_04 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LD0RA_0LE0LF_1LA0LE_1RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RD_1RD0LA_0RE0RF_1RA0RE_1LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20040_05 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20040_06 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LD1RE_0LE1RG_1RF0LB_0LA0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20040_07 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20040_08 : ~halts (TM_from_str "1RB1RB_0RC1LD_1RD0LD_0LE0RA_1LA1LF_1LG---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RD_1LD0RD_0RE0LA_1RA1RF_1RG---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_20040_09 : ~halts (TM_from_str "1RB1RB_0RC1LD_1RD1RE_1LE0LF_0RA0LB_1RB0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RD_1LD1LE_1RE0RF_0LA0RB_1LB0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20040_10 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LC1RD_0RA0LE_1LB1LF_0LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RC1LD_0LA0RE_1RB1RF_0RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_20040_11 : ~halts (TM_from_str "1RB1RB_0RC1LG_0LD0RA_1LE---_0LF0LB_1LA0LC_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RG_0RD0LA_1RE---_0RF0RB_1RA0RC_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_20040_12 : ~halts (TM_from_str "1RB1RB_0RC1LG_0LD0RA_1LE0LB_0LF0LD_1LA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RG_0RD0LA_1RE0RB_0RF0RD_1RA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_20040_13 : ~halts (TM_from_str "1RB1RB_0RC1RB_0LD0RA_1LE---_0LG0LF_0RC0LB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LB_0RD0LA_1RE---_0RG0RF_0LC0RB_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20040_14 : ~halts (TM_from_str "1RB1RB_0RC1RB_1LD0RA_0LD1LE_1LF0RA_0LG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LB_1RD0LA_0RD1RE_1RF0LA_0RG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.
