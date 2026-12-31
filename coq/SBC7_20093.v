(* SBC7_20093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20093_00 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RA_0LE0RG_1RF1LD_0RC---_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20093_01 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RF_0LA1RB_0LB1LF_1LG0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LF_0RA1LB_0RB1RF_1RG0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20093_02 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RF_0LA1RB_1LD1LF_1LG0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LF_0RA1LB_1RD1RF_1RG0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20093_03 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1RF_0LA0RB_1LD---_0RD1RG_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20093_04 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1RG_0LA0RB_0LF---_0RC1RC_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20093_05 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1RG_0LA0RB_0LF---_0RC1RD_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20093_06 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RG_1LB1RB_1LF1LB_1RA1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20093_07 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RG_1LB1RB_1LF1LB_1RA1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20093_08 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD1RA_0LE0RG_1RB1LD_---0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20093_09 : ~halts (TM_from_str "1RB1RC_0RC0LF_1RD0RG_1LE0RA_1LF0LF_1RA1LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20093_10 : ~halts (TM_from_str "1RB1RC_0RC0LG_0LD0RF_0RE1LE_1LF1LB_0LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RG_0RD0LF_0LE1RE_1RF1RB_0RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20093_11 : ~halts (TM_from_str "1RB1RC_0RC0LG_1RD0LE_1RE0RF_1LC1LB_1RA---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20093_12 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD0LB_1RE0LG_0RF1RA_1LC---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20093_13 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1RG_1RE0LB_0LF---_0LA1LF_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1LG_1LE0RB_0RF---_0RA1RF_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20093_14 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LD_0RE0RA_0LF---_1LG1RF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
