(* SBC7_14807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14807_00 : ~halts (TM_from_str "1RB0RE_0LC0LF_0RE0LD_1LB1RG_1RF0RE_1RA1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14807_01 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0LD_1LC0RF_1RD1LA_0RA1LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE0RD_1RC0LF_1LD1RA_0LA1RF_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14807_02 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE1LD_0RA---_0LF1RB_1RG1LC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE1RD_0LA---_0RF1LB_1LG1RC_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14807_03 : ~halts (TM_from_str "1RB0RE_0LC0RA_---1LD_1LE0RB_1RF0LF_1RB1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14807_04 : ~halts (TM_from_str "1RB0RE_0LC0RA_---1LD_1LE0RG_1RF0LF_1RB1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14807_05 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LF0RD_0RE1LB_1LB1RF_1RG0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14807_06 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LF1RD_0LA1RG_1LB1RF_1RF1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14807_07 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RE0LD_1LB1RG_1RF0RB_1RA1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14807_08 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RE0LD_1LB1RG_1RF0RE_1RA1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14807_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14807_10 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RC_1RE0LC_0LA0RF_0RG1LA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14807_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RC_1RE0LC_0LA1RF_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14807_12 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RC_1RE0LC_0LA1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14807_13 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RC_1RE0LC_0LA1RF_1RG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14807_14 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1RC_1RE0LC_1LB0RF_0RG1LA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
