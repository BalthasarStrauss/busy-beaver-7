(* SBC7_16740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16740_00 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1RF_1LE0LB_0LA1LE_0LB1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1LF_1RE0RB_0RA1RE_0RB1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16740_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1RF_1LE0LB_0LA1LE_1LF1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1LF_1RE0RB_0RA1RE_1RF1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16740_02 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1RF_1LE0LB_0LA1LE_1RC1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1LF_1RE0RB_0RA1RE_1LC1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16740_03 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1RF_1LE0LB_0LA1LE_1RE1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1LF_1RE0RB_0RA1RE_1LE1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16740_04 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD0LC_1LE0RF_1RF1LA_0RA1LE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16740_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD0LF_1RE0RF_1LA1LF_0RA1LE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_16740_06 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD0RE_1LE0RA_0LF---_0LG0LC_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G A [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16740_07 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD1RE_1LE0RF_0LF0LA_0RA0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16740_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LB1LD_0RE0LE_1LA1RF_0LD---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16740_09 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LB1RD_0LE---_1LA1LF_0RF0LE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16740_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LC1RD_0RE0LD_1LF0RB_0LA---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16740_11 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD---_1LE0LF_0LF1RF_1RG1LD_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16740_12 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE0LF_1RC0LC_1RE0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16740_13 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE0LF_1RC0LC_1RE1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16740_14 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1LE_1LA---_1LB0LF_0LB1LD_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1RE_1RA---_1RB0RF_0RB1RD_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
