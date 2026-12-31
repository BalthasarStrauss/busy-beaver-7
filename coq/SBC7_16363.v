(* SBC7_16363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16363_00 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE0RD_0RB1LA_1LF---_1RF0LD_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16363_01 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE1RD_1LE1RC_1RF0LD_1LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16363_02 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LA0LD_1RE1RF_0RB0LC_0RE1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16363_03 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LA0LD_1RE1RF_0RB0LE_0RE1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16363_04 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LA0RD_0RE0LC_1LF0RG_0RD1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16363_05 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1LC_1RE0LA_1LC0RA_0RB---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_1RD1RC_1LE0RA_1RC0LA_0LB---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100101 d1=110101 d1a=11 *)
Lemma sbc7_16363_06 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LE1RD_1RE---_1RC0RA_1LB1RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;0] [1] [1;0;0;1;0;1] [1;1;0;1;0;1] [1;0;1;0;1;0] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16363_07 : ~halts (TM_from_str "1RB1LF_0LC0RG_1RA1RD_1RE0LF_1LD0RA_0RC0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16363_08 : ~halts (TM_from_str "1RB1LF_0LC0RG_1RE1LD_0LE1RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_1LE1RD_0RE1LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16363_09 : ~halts (TM_from_str "1RB1LF_0LC1LA_0RE0LD_1LB1RC_1RF0RG_1LC1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RA_0LE0RD_1RB1LC_1LF0LG_1RC1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16363_10 : ~halts (TM_from_str "1RB1LF_0LC1LB_0RC1RD_1RE0RB_1LA0LC_0LG0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RB_0LC1LD_1LE0LB_1RA0RC_0RG0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16363_11 : ~halts (TM_from_str "1RB1LF_0LC1LB_0RC1RD_1RE0RE_1LA0LC_0LG0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RB_0LC1LD_1LE0LE_1RA0RC_0RG0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16363_12 : ~halts (TM_from_str "1RB1LF_0LC1LB_1LD0RD_1RE1RA_0RB0RG_---0LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RB_1RD0LD_1LE1LA_0LB0LG_---0RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16363_13 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RC1RD_1RE0RB_1LA0LC_0LG0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_0LC1LD_1LE0LB_1RA0RC_0RG0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16363_14 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
