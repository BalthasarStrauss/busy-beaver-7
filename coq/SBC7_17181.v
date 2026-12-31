(* SBC7_17181.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17181) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17181_00 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LG0LD_0RE1LA_1RA0RE_0RD---_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17181_01 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LG0LD_1RE1LC_1RA0LB_1RB---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17181_02 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RE0LD_1RC1LE_0LA1RA_0LB---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_0LE0RD_1LC1RE_0RA1LA_0RB---_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17181_03 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD0LB_1RE0RG_0RC0RA_0LE---_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_17181_04 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LE1LD_1LB0RF_0RA0LF_1RA1RE_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A E [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17181_05 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE0LD_1LB0RC_0LA0RD_0RA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE0RD_1RB0LC_0RA0LD_0LA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17181_06 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE0LD_1LE1RE_0RF0RF_0RA0LB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17181_07 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB0RA_---1LA_1LB0RA_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE1RD_0RB0LA_---1RA_1RB0LA_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17181_08 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB0RE_---1LA_1LB0RA_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE1RD_0RB0LE_---1RA_1RB0LA_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17181_09 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RB_---1LA_1LB0RA_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE1RD_0RB1LB_---1RA_1RB0LA_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17181_10 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE1LD_0LB1RF_0RA0RE_---0RB_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17181_11 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_0LE1RB_0LC1LB_0RA0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_0RE1LB_0RC1RB_0LA0RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17181_12 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RF1LD_1LE---_1LF0RG_0LB0RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_1LF1RD_1RE---_1RF0LG_0RB0LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17181_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE0LG_1LA0RE_1RE0LD_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G F E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_17181_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_1LA1RC_1RD1LC_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_1RA1LC_1LD1RC_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.
