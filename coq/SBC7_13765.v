(* SBC7_13765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13765_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_0RE1LF_1LA---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_0LE1RF_1RA---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13765_01 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_1LA0LF_0RD---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_1RA0RF_0LD---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13765_02 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_1LA1LF_1LA---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_1RA1RF_1RA---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_13765_03 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_1LB1LE_1LA0LF_0LG1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_1RB1RE_1RA0RF_0RG1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13765_04 : ~halts (TM_from_str "1RB0LD_1RC0RC_1RD0LE_1LC0RF_0LA1RD_0RG0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=111010 d1a=111 *)
Lemma sbc7_13765_05 : ~halts (TM_from_str "1RB0LD_1RC0RC_1RD1LF_0RE0LG_1RF---_1LD0RB_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [0;1;0;0] [0] [1;0;0;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13765_06 : ~halts (TM_from_str "1RB0LD_1RC0RD_0LD---_1LG0RE_1RF0LA_1LG0RD_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_0RD---_1RG0LE_1LF0RA_1RG0LD_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C G A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13765_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_0RD---_1LE1RF_0LF0RA_0RG1RD_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=111100 d1a=11 *)
Lemma sbc7_13765_08 : ~halts (TM_from_str "1RB0LD_1RC0RD_0RD0RC_1LE0RA_0LF---_0RA0LG_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13765_09 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RF_0LE1RD_0RA0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13765_10 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB---_0LA1RE_1LF1RF_0RA1LG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_13765_11 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD1RE_0LE0LF_1RF1LA_0RB1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13765_12 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD1RG_1LE0RA_1LA1LF_0LA1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1LD1LG_1RE0LA_1RA1RF_0RA1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13765_13 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD1RG_1LE0RA_1LA1LF_0LA1LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1LD1LG_1RE0LA_1RA1RF_0RA1RF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13765_14 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD1RG_1LE0RA_1LA1RF_0LA1LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LD_1LD1LG_1RE0LA_1RA1LF_0RA1RF_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
