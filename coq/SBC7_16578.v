(* SBC7_16578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16578_00 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_1RA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16578_01 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_1RA---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16578_02 : ~halts (TM_from_str "1RB1LG_1RC1RD_0RD0LF_1LE1RG_0LB0RC_1LE---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16578_03 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0LF_0LC0RE_---1LF_0LA0RA_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD0RF_0RC0LE_---1RF_0RA0LA_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16578_04 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RD_0RE0LD_1RF1RA_1LD0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_16578_05 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD0RF_1LE0LD_0LA0RE_1LG0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD0LF_1RE0RD_0RA0LE_1RG0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_16578_06 : ~halts (TM_from_str "1RB1LG_1RC1RE_0RD---_1RE0LA_1RF0RB_0LA0LA_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16578_07 : ~halts (TM_from_str "1RB1LG_1RC1RE_0RD0LE_1RE1RG_1LF---_0LB0RC_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16578_08 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG0LE_0LD0LF_1LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16578_09 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG0LE_0RF0LE_0LC---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16578_10 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG0LE_1LD1LF_0RD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16578_11 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG0LE_1LD1RF_0LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16578_12 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG1LB_0RF0LE_0LC---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16578_13 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0RA_0LG1LB_1LD0LF_---0LE_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16578_14 : ~halts (TM_from_str "1RB1LG_1RC1RE_1RD---_1RE0RG_1RF0RB_0LA0LA_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B G [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.
