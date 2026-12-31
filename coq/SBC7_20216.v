(* SBC7_20216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20216_00 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD0LF_1RE0RG_1LF0RC_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20216_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LE_0RA1LF_1LC0RB_1RA0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101000 d1=101001 d1a=- *)
Lemma sbc7_20216_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA0LE_0LF---_1LG1RC_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C B [0] [0] [1;0;0] [0] [1;0;1;0;0;0] [1;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20216_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA1RA_1LF0LE_1LG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_0RG0LF_1RD0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_0LG0RF_1LD0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_05 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_0RG0LF_1RG0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_0LG0RF_1LG0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_1RG0LF_0LC0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_1LG0RF_0RC0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_07 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_1RG0LF_0LC0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_1LG0RF_0RC0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_08 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_1RG0LF_1RG0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_1LG0RF_1LG0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_09 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LG_1RD0LF_0LC0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RG_1LD0RF_0RC0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_10 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LG_1RD0LF_1RD0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RG_1LD0RF_1LD0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20216_11 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LG_1RD0LF_1RE0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RG_1LD0RF_1LE0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_20216_12 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LE_1LA---_0LB1LF_0LC0LG_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RE_1RA---_0RB1RF_0RC0RG_0RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A A B [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_20216_13 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LE_1LA---_0LB1LF_0LE0LG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RE_1RA---_0RB1RF_0RE0RG_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B E [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20216_14 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LD_1LC1RE_0LF0RB_0LG1LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
