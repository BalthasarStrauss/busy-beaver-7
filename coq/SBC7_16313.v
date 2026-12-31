(* SBC7_16313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16313_00 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RF_---0LA_0LB0RG_0LA1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LF_---0RA_0RB0LG_0RA1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16313_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RF_---0LA_0LB0RG_0LA1RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LF_---0RA_0RB0LG_0RA1LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16313_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0RC_1LE0RA_0RE0LF_0LB0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_16313_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1LE_1LC0RB_---0LF_0LD1LG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1RE_1RC0LB_---0RF_0RD1RG_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [0] [1] [1] [1] [1;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16313_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RG_0LA1RG_---0LF_1LD0RC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16313_05 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_0LA0RB_1LD1RF_1RG0RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16313_06 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RD_0LE0LB_0RC0LF_1RG1LF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16313_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RD_1LE1RA_1LF1RF_0LG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16313_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RG_1LE1RD_1LF1RF_1RC0LA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16313_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RG_1LE1RF_1LF1LC_1RC0LA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16313_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0RG_1LE1RF_1LF1RF_1RC0LA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_16313_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD1RE_0RE---_0LF0RE_1LG0LF_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD1LE_0LE---_0RF0LE_1RG0RF_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_16313_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD1RE_0RE---_0LF0RE_1LG0LF_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD1LE_0LE---_0RF0LE_1RG0RF_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16313_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD1RG_1LE---_1RA0LF_1LA1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16313_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LE_0LG0LA_0RF1RG_---0LC_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
