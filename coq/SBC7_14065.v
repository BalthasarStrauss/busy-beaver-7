(* SBC7_14065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14065) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14065_00 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1RF0LA_1LD1RF_1LA0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14065_01 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1LF_0LB0LA_0RC0RA_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD1RF_0RB0RA_0LC0LA_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14065_02 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1RA_0LF0LA_0RC1LD_0RB1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14065_03 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD0RB_1LA1RG_0LA1RF_1LA---_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14065_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD---_0RF0LE_0RG1LF_1LA0RE_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14065_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD---_1RG0LE_0RD1LF_1LA0RE_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14065_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_---1LA_0LB0LG_1LD1RB_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_---1RA_0RB0RG_1RD1LB_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14065_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1LE1LA_1RB0LD_1LD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1RE1RA_1LB0RD_1RD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14065_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_1LE1LA_1RB0LD_1LD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LF_1RE1RA_1LB0RD_1RD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D E [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14065_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RE_1LE---_0LF0RA_1LA0LG_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LE_1RE---_0RF0LA_1RA0RG_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14065_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1LA_1LE0RG_0LF0RA_1RG0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1RA_1RE0LG_0RF0LA_1LG0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14065_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_0LG1RA_1LF1LE_0LD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LA_0RG1LA_1RF1RE_0RD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_14065_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RB_1RE0LC_0LB0LF_---1LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14065_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LF0LA_1LA0LG_0LD0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RF0RA_1RA0RG_0RD0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D F [0] [0] [1] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14065_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LF0LA_1LA1LG_0LD0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RF0RA_1RA1RG_0RD0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D F [0] [0] [1] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.
