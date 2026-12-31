(* SBC7_17199.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17199) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17199_00 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RB0LD_1LE0RC_1LC0LG_0LF0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_1LB0RD_1RE0LC_1RC0RG_0RF0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_17199_01 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LD_0LE0RD_1LF---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17199_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LA1LD_1LE0RG_1RF0LB_1RD0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RA1RD_1RE0LG_1LF0RB_1LD0LA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17199_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE---_1RF0LC_1LF0RA_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE---_1LF0RC_1RF0LA_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17199_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE---_1RF0LC_1LF0RA_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE---_1LF0RC_1RF0LA_0LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17199_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LG1LD_1LE---_1RF0LC_1LF0RA_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RG1RD_1RE---_1LF0RC_1RF0LA_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17199_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_0LD1RG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_0RD1LG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17199_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_1LF1RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_1RF1LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17199_08 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LE0RD_0RA0LB_1RD0LG_0RC---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17199_09 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LE0RD_0RA0LB_1RD0LG_0RC---_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17199_10 : ~halts (TM_from_str "1RB1RF_1LC1LC_0RA0LD_1LE1RE_1RC0LE_1RG---_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17199_11 : ~halts (TM_from_str "1RB1RF_1LC1LC_0RA0LD_1LE1RE_1RC0LE_1RG---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17199_12 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_0LB1LE_0RA0RE_---0RG_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A D [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17199_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_17199_14 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA1LD_0LE0LG_1LB0RD_1LF1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LA1RD_0RE0RG_1RB0LD_1RF1RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.
