(* SBC7_19990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19990_00 : ~halts (TM_from_str "1RB1LG_1RC0LD_0RD1RC_1LE0RB_0RE1LF_0LA---_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_19990_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LC_1LF0RE_1RF0RD_1RD0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19990_02 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD0RA_---1RE_1LF1RG_0RD0LA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19990_03 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0LA_1LE0RE_0LF0LG_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0RA_1RE0LE_0RF0RG_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011111 d1a=- *)
Lemma sbc7_19990_04 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1RE_---0LB_1RF1RG_0RG0LC_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19990_05 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD---_1LF1RE_0RD1RF_0LA1RC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD---_1RF1LE_0LD1LF_0RA1LC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19990_06 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1LF_0RC0RE_---0LD_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1RF_0LC0LE_---0RD_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19990_07 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1LE_1LB1RB_---0LF_0LB0LA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1RE_1RB1LB_---0RF_0RB0RA_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C G [1] [0] [0;1;1] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19990_08 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1LE_1LB1RB_---0LF_1RD0LA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1RE_1RB1LB_---0RF_1LD0RA_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C G [1] [0] [0;1;1] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19990_09 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0RF_0LF0LE_---0LF_1RA0LG_1LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19990_10 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1RF_1LE0LB_0LF1LE_0LA0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1LF_1RE0RB_0RF1RE_0RA0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat C F E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19990_11 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1RF_1LE0LB_0LF1LE_1LA0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1LF_1RE0RB_0RF1RE_1RA0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19990_12 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1RF_1LE0LB_0LF1LE_1RG0LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1LF_1RE0RB_0RF1RE_1LG0RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat C F E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19990_13 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_---1RE_1LD1LF_0RD0LA_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19990_14 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_---1RE_1LF---_0RD0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
