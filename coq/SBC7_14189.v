(* SBC7_14189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14189_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD0LA_1RE---_1LA1LC_0LG0RA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD0RA_1LE---_1RA1RC_0RG0LA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14189_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD1RG_0LE0LA_1LF0LB_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD1LG_0RE0RA_1RF0RB_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14189_02 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB0RD_1LE0RE_0LF0LA_1LG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RB0LD_1RE0LE_0RF0RA_1RG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14189_03 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB1RD_0LE0RA_---1LF_1LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RB1LD_0RE0LA_---1RF_1RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14189_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1LG---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1RG---_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B B [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14189_05 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RF_0LB---_0LA0RG_1RG1LE_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14189_06 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LF_0LB---_0LC0RA_1LA1RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14189_07 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LF_0LB---_0LC0RA_1LA1RG_0RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14189_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LF_0LB---_0LC0RA_1LA1RG_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14189_09 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LF_0LB0RD_1LC0LG_1RA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RF_0RB0LD_1RC0RG_1LA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14189_10 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RG_0LE0LA_0LB1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LG_0RE0RA_0RB1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14189_11 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RB_1RE0LA_0LB---_0RG0LE_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14189_12 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RD_1RE0LA_0LB---_0RG0LE_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14189_13 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RE_1RE---_0RF---_1LG1RB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14189_14 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RE_1RE---_0RF0LG_1LG1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
