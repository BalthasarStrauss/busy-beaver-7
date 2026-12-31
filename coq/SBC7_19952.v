(* SBC7_19952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LA_0RE---_1LD1LF_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RA_0LE---_1RD1RF_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LD_0RE---_1LF0RF_0LA1LB_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RD_0LE---_1RF0LF_0RA1RB_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1LD_0RE---_1LF1LA_0LA0RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1RD_0LE---_1RF1RA_0RA0LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RB_0RE---_1LF0LD_0LA0RA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LB_0LE---_1RF0RD_0RA0LA_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19952_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_0LD1RD_1RE0RA_1LB0LA_1LD0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0RD1LD_1LE0LA_1RB0RA_1RD0RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_19952_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0LA_0RE0LA_1LE0LF_1LB0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0RA_0LE0RA_1RE0RF_1RB0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_19952_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0LA_0RE0LA_1LE0LF_1LB0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0RA_0LE0RA_1RE0RF_1RB0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_19952_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD1LC_0RE0LA_1LE0LF_1LB0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD1RC_0LE0RA_1RE0RF_1RB0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_19952_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD1RA_1RE---_1LF1LG_0RE0LE_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD1LA_1LE---_1RF1RG_0LE0RE_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LB1RD_0RE0LA_1RC0RB_1LC---_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19952_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LB1RD_1RE0RA_1LB0LA_1LD0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RB1LD_1LE0LA_1RB0RA_1RD0RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD---_1RD0RE_1LF0RG_0LA0RC_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD---_1LD0LE_1RF0LG_0RA0LC_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD---_1RD0RE_1LF0RG_0LA0RG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD---_1LD0LE_1RF0LG_0RA0LG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19952_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0LD_0RE---_0RF1LF_0LA1LB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0RD_0LE---_0LF1RF_0RA1RB_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19952_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0LD_0RE---_1LA1LF_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0RD_0LE---_1RA1RF_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
