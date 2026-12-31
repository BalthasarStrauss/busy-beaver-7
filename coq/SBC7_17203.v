(* SBC7_17203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17203_00 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_0LC---_1LF0LA_0RA0RF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0RD_0RC---_1RF0RA_0LA0LF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17203_01 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LF0LD_0LE0LB_1RC0LA_0RE1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17203_02 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LG0LD_0RE0LB_1RA0RE_0RD---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17203_03 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA1LD_0RE0LC_1RA0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LA1RD_0LE0RC_1LA0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17203_04 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RC0LD_1LE1RE_0RF0RF_0RA0LB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17203_05 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LE1RE_0RF0RF_0RA0LB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17203_06 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE1LD_0LB0LF_0RA0RE_0RD0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17203_07 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE0RC_0RE1LB_0LD0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE0LC_0LE1RB_0RD0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17203_08 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE1LB_0RD0LE_1LF0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE1RB_0LD0RE_1RF0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17203_09 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE1LB_0RD0RG_1LF0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE1RB_0LD0LG_1RF0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17203_10 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RF0LD_1LE1LB_0RD1LE_1LF0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1LF0RD_1RE1RB_0LD1RE_1RF0LA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=1 *)
Lemma sbc7_17203_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_---0LD_1LE1LG_0RA1LA_1LD0RE_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_---0RD_1RE1RG_0LA1RA_1RD0LE_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17203_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_---1LD_1RE0LA_1LA0RB_0LD0LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A E [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17203_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0RD_1RG0LE_1RF0LG_0RC---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17203_14 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0RD_0RA0LB_1RD0LG_0RC---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
