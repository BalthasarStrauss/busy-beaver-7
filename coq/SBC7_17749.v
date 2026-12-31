(* SBC7_17749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17749_00 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RE_1LB1LF_0RF0RC_1LG0LA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LE_1RB1RF_0LF0LC_1RG0RA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17749_01 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17749_02 : ~halts (TM_from_str "1RB---_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RG_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LG_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17749_03 : ~halts (TM_from_str "1RB---_0RC1LD_1RD0RF_1LE1RD_1LG1LF_1RB0LE_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD0LF_1RE1LD_1RG1RF_1LB0RE_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17749_04 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_0LE0LA_0LG0LF_1LB1LD_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_0RE0RA_0RG0RF_1RB1RD_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_17749_05 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_1LB1LF_0RA0RF_0LG0RD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_1RB1RF_0LA0LF_0RG0LD_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17749_06 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RE_1LE0LA_0RG0LF_1LB1LD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LE_1RE0RA_0LG0RF_1RB1RD_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17749_07 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0LG_0LF0LA_1RC0LB_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0RG_0RF0RA_1LC0RB_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17749_08 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB0RA_0LF0LA_0LG0LB_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB0LA_0RF0RA_0RG0RB_1LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17749_09 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1LG_0LF1RD_0RG0LB_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1RG_0RF1LD_0LG0RB_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17749_10 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RF_1LB1RA_0LF0LC_0LG0LB_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LF_1RB1LA_0RF0RC_0RG0RB_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17749_11 : ~halts (TM_from_str "1RB---_0RC1LE_0LD1RG_1LB0RA_0RF0LA_0LG1LF_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0RD1LG_1RB0LA_0LF0RA_0RG1RF_1LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17749_12 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RE_1LD1LE_0LF0LA_1RB0LG_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LE_1RD1RE_0RF0RA_1LB0RG_1RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17749_13 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RF_1LB0LG_1LD0LA_0RE0RC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LF_1RB0RG_1RD0RA_0LE0LC_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17749_14 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LB_0RE0RC_1LF0LA_1LB0LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RB_0LE0LC_1RF0RA_1RB0RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
