(* SBC7_14754.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14754) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_00 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LF1RA_0LA0LF_0RG---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RF1LA_0RA0RF_0LG---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_01 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LE_1LF1RA_0LA1LG_0LA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RE_1RF1LA_0RA1RG_0RA0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_02 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_---1RE_1RB0RG_0LE0RC_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_---1LE_1LB0LG_0RE0LC_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_03 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_---1RE_1RB0RG_0LE0RC_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_---1LE_1LB0LG_0RE0LC_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_04 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_---1RE_1RB0RG_0LE0RC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_---1LE_1LB0LG_0RE0LC_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_05 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_1LF0LE_0RC---_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_1RF0RE_0LC---_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14754_06 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_1LF0LE_0RC0LG_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_1RF0RE_0LC0RG_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_07 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_1LF0LE_0RC0LG_0LA1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_1RF0RE_0LC0RG_0RA1LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_08 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_1LF0LE_0RC0RC_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_1RF0RE_0LC0LC_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_09 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_1LF0LE_0RC0RE_0LA1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_1RF0RE_0LC0LE_0RA1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14754_10 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_1RA0LE_1LC---_1LG0RC_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_1LA0RE_1RC---_1RG0LC_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14754_11 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LF_1RA0LE_1LC---_1LG0RD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RF_1LA0RE_1RC---_1RG0LD_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_12 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LG_1LG0LE_0RF---_1RA0RC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RG_1RG0RE_0LF---_1LA0LC_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14754_13 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LG_1LG0LE_0RF---_1RA0RF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RG_1RG0RE_0LF---_1LA0LF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14754_14 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA0LG_1LG1LE_0RF---_0RC0LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA0RG_1RG1RE_0LF---_0LC0RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.
