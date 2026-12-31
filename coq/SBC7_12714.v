(* SBC7_12714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12714_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LC0LD_1RB0LE_1LF1RC_1LD1LG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RC0RD_1LB0RE_1RF1LC_1RD1RG_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12714_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE---_0RF0LB_0LA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12714_02 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE1RA_0LF1RB_1LC1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12714_03 : ~halts (TM_from_str "1RB---_0RC1LB_1LD0RD_0LE1LB_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD0LD_0RE1RB_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12714_04 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RD_0LE1LB_1RB1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LD_0RE1RB_1LB1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12714_05 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0LE_1LE0RE_0LF0RE_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12714_06 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_12714_07 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_0LF0LB_1LB1LG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_0RF0RB_1RB1RG_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_12714_08 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RG_1LE1LB_0LF0LA_1LB1LE_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RA0LG_1RE1RB_0RF0RA_1RB1RE_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12714_09 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0RG_0LE0LF_1RB1LA_1LC0LG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RD0LG_0RE0RF_1LB1RA_1RC0RG_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12714_10 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0RG_1LE1LB_0LA1LF_0LG0LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RD0LG_1RE1RB_0RA1RF_0RG0RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12714_11 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RE_0LE0RF_1RB0LB_0RG0RF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12714_12 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RF_0LE0RG_0LF0RD_1RA0LB_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12714_13 : ~halts (TM_from_str "1RB---_0RC1LD_1LD1RG_0LE0RD_1RA0LF_0LB1LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12714_14 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_1LE1RG_0RE1LF_0LB0LA_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LB_1RE1LG_0LE1RF_0RB0RA_0RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
