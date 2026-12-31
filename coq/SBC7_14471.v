(* SBC7_14471.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14471) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14471_00 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0LA_0RE---_1RF1LC_1LB0LA_1LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14471_01 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0RE_1RE0LB_1RF---_1LD0LA_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14471_02 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD0LA_0RE0LE_1LF1RC_0LB1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14471_03 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD0LG_1RE0LC_1LA0RF_1RC---_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14471_04 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD1LF_1LE0LC_1LB1LF_0LA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD1RF_1RE0RC_1RB1RF_0RA0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14471_05 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD1LF_1LE0LE_1LB1LF_0LA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD1RF_1RE0RE_1RB1RF_0RA0RD_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14471_06 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0LA_1LD0LE_1LF0RA_0LB1LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14471_07 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0LA_1LE0LA_1LF0LE_0LB1LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14471_08 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14471_09 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LG---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RG---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14471_10 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LG---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RG---_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14471_11 : ~halts (TM_from_str "1RB0RA_0RC0RB_1RD0RB_0RE1RG_1LD0LF_1LG---_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [1] [0;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14471_12 : ~halts (TM_from_str "1RB0RA_0RC0RC_0LD1RF_0LE0RB_1RA1LC_1LE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14471_13 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RE_0LE0LB_1RA1RF_0LG---_1RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14471_14 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE---_1RB0LF_1RA0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
