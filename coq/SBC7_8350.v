(* SBC7_8350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=10 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8350_00 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LE0RD_0LA0RB_1LF0RC_1RC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RE0LD_0RA0LB_1RF0LC_1LC0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [1;0] [0;0] [0;1] [0;0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=10001100 d1=11001100 d1a=11 *)
Lemma sbc7_8350_01 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RG1LD_0LE1LE_0LF0LC_1RG0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_1LG1RD_0RE1RE_0RF0RC_1LG0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E F [0] [0] [1;1;1;0] [0] [1;0;0;0;1;1;0;0] [1;1;0;0;1;1;0;0] [1;1;1;0;1;1;1;0] [1;1] [0;1;1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=25000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8350_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA1LB_1RE0LE_0LA0RF_1RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA1RB_1LE0RE_0RA0LF_1LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 25000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8350_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_0RE---_0LF1LA_1LA0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_0LE---_0RF1RA_1RA0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7 mir=True T0=25000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_8350_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LE_1LF0RE_1RB0LD_0RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RE_1RF0LE_1LB0RD_0LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 25000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=10 qR=00 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8350_05 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LA_1LA1LE_0RC0LF_0LE---_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RA_1RA1RE_0LC0RF_0RE---_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1;0] [0;0] [0;1;0] [0;0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=01 qR=11 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8350_06 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RF0LD_0RE1LG_0LB---_1RD1RA_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0;1] [1;1] [0;1] [1;1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8350_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_0LE1RA_1RF0LG_0LB0RD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G A [0;0] [1;1] [0;1] [1;1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8350_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0RG_1RA1LE_0LC0LC_---0RD_0LE1RE") c0.
Proof. solve_sbc7_vm 25000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8350_09 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_0LC1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101000 d1=101011 d1a=101011 *)
Lemma sbc7_8350_10 : ~halts (TM_from_str "1RB0RB_0RC---_1LD0LA_0RE1RF_1RC1RD_1LG0LF_1LB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=01 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8350_11 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0LG_0RE1LA_1LF1RC_0LC---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8350_12 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LA1RE_---0LE_0RG0LF_0RC1LA_0LA1RG") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8350_13 : ~halts (TM_from_str "1RB0RB_0RC1RD_1LD1RF_0LE1LG_1RB0LB_0RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=10 qR=10 d0=110101 d1=110110 d1a=1 *)
