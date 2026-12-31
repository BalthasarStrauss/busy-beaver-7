(* SBC7_13900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13900_00 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RA_1LA0LB_1LF1LB_0LA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LA_1RA0RB_1RF1RB_0RA0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13900_01 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1LC_1LA0RC_0LF1RG_---1RC_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1RC_1RA0LC_0RF1LG_---1LC_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13900_02 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RC_0LA1LB_1LF0RA_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LC_0RA1RB_1RF0LA_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13900_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RC_0LA1LF_1LD0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LC_0RA1RF_1RD0LA_0LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_13900_04 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RF_0LA1RD_1RF0RA_1LB---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LF_0RA1LD_1LF0LA_1RB---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13900_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RF_1LA0RE_1RC1LB_0LB---_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13900_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD---_1LA0RE_0RF1LD_1RG0LE_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13900_07 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD---_1LA0RE_0RF1LD_1RG1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13900_08 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0LG_1LE0LB_1RF1LC_1LD0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0RG_1RE0RB_1LF1RC_1RD0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13900_09 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RG_1LC0LE_1LF1LC_0LA0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13900_10 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LB0RD_1LE0RE_0LF0LA_1LG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RB0LD_1RE0LE_0RF0RA_1RG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13900_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RB_1LD1LG_1RA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13900_12 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_0LA0RG_1LD1RD_1RA1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13900_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1LG_1LE0LF_0RA0LC_0LE0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1RG_1RE0RF_0LA0RC_0RE0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_13900_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RE_0LA0LG_1RA0RF_0LC---_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
