(* SBC7_20000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_20000_00 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RA_0LB1LF_1LF0LC_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD0LA_0RB1RF_1RF0RC_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C B G [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20000_01 : ~halts (TM_from_str "1RB1RA_0RC0LG_0RD0RB_1LD1LE_0LF0LB_0LA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RG_0LD0LB_1RD1RE_0RF0RB_0RA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20000_02 : ~halts (TM_from_str "1RB1RA_0RC0LG_0RD0RB_1LD1LE_0LF0LB_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RG_0LD0LB_1RD1RE_0RF0RB_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_20000_03 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD1RA_1LD1LE_0LF0LD_1LB---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD1LA_1RD1RE_0RF0RD_1RB---_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_20000_04 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD1RA_1LD1LE_0LF0LD_1LB---_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD1LA_1RD1RE_0RF0RD_1RB---_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_20000_05 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD1RA_1LD1LE_0LF0LD_1LB---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD1LA_1RD1RE_0RF0RD_1RB---_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_20000_06 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LB1RC_0RA0LE_0LF1LG_1LD---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20000_07 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LE_0LC---_1LF0LG_0RA0LG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20000_08 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LE_0LC---_1LF0LG_0RA1RC_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20000_09 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD0LE_1RE---_1LF1LB_0RA0LG_0LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20000_10 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD1RG_1RE---_1LF0LE_0RA0LG_0LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0101 d1=1111 d1a=- *)
Lemma sbc7_20000_11 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD1LE_0LE---_1RA0LF_1LG0RC_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LF_1RD1RE_0RE---_1LA0RF_1RG0LC_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A F E [1] [0] [1] [0] [0;1;0;1] [1;1;1;1] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20000_12 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1LF_1RE---_0LF1RA_1LG0LC_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20000_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1LG_1LC1RE_0RF---_0LF0LD_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=1111 d1=1110 d1a=1 *)
Lemma sbc7_20000_14 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LE_1LC0RA_0LF1LF_1LA0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [0] [1] [1;1;1;1] [1;1;1;0] [0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.
