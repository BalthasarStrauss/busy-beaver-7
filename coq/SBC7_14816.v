(* SBC7_14816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14816_00 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1RC_1RE1RF_1LD1RG_---0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14816_01 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RF1LD_1LE0LG_0RB0LB_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RB_1LF1RD_1RE0RG_0LB0RB_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_02 : ~halts (TM_from_str "1RB0RE_0LC1LC_0RA0LD_1RE0LE_0RF0RG_1LA1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_03 : ~halts (TM_from_str "1RB0RE_0LC1LC_0RA0LD_1RE0LE_0RF1RG_1LG1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_04 : ~halts (TM_from_str "1RB0RE_0LC1LC_0RA0LD_1RE0LG_0RF---_1LA1RC_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_05 : ~halts (TM_from_str "1RB0RE_0LC1LC_0RA0LD_1RE1LG_0RF---_1LA1RC_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_06 : ~halts (TM_from_str "1RB0RE_0LC1LC_0RA0LD_1RE1LG_0RF---_1LA1RC_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14816_07 : ~halts (TM_from_str "1RB0RE_0LC1LC_0RA0LD_1RE1LG_0RF---_1LA1RC_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_08 : ~halts (TM_from_str "1RB0RE_0LC1LC_0RF0LD_0LE---_1RC1LB_1LD1RG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RC_0LF0RD_0RE---_1LC1RB_1RD1LG_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14816_09 : ~halts (TM_from_str "1RB0RE_0LC1LC_1RF1RD_0LE---_0RF1LB_0RG0LA_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_10 : ~halts (TM_from_str "1RB0RE_0LC1LC_1RG1RD_1LA---_0RG0LF_1LB1RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14816_11 : ~halts (TM_from_str "1RB0RE_0LC1LD_0LD0RC_1LE0LA_1RF0LG_---0RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_0RD0LC_1RE0RA_1LF0RG_---0LG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14816_12 : ~halts (TM_from_str "1RB0RE_0LC1LD_0LF1RD_0LA1RG_1LB1RF_1RF1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14816_13 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RF0LD_0LE1RG_1RC1LB_1LD1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_0LF0RD_0RE1LG_1LC1RB_1RD1RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14816_14 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_0LE0LA_1LF1RA_1LG---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_0RE0RA_1RF1LA_1RG---_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
