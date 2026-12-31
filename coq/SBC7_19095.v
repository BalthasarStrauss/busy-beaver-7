(* SBC7_19095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19095_00 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RA_1LB0LB_0LD0LF_1RB0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD1LA_1RB0RB_0RD0RF_1LB0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19095_01 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RF_1RB1LA_0LD0RB_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19095_02 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD0LA_0RE0LA_0LF0LG_1LB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD0RA_0LE0RA_0RF0RG_1RB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19095_03 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD0LA_1LB0RC_1LF---_0LD0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD0RA_1RB0LC_1RF---_0RD0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19095_04 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1LC_1LB0RC_1LF---_0LD0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD1RC_1RB0LC_1RF---_0RD0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19095_05 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1LB_0LA0RF_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19095_06 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1LB_0LA0RG_0LD---_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19095_07 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1LB_0LA0RG_0LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19095_08 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1LB_0LA0RG_0LD---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19095_09 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1LB_0LA0RG_0LG---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19095_10 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1LB_0LA1LC_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19095_11 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1LB_0LA1LD_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19095_12 : ~halts (TM_from_str "1RB0RF_0RC1LF_1LD1RA_0LE1LG_1RA1LB_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RF_1RD1LA_0RE1RG_1LA1RB_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19095_13 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LE_0LC1RA_1LC1RE_---1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19095_14 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LE_0LC1RA_1LC1RE_---1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
