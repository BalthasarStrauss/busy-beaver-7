(* SBC7_14458.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14458) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14458_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB1LA_0RE0RF_0LF0RB_1LB---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14458_01 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD---_1LE1RF_0LB0RF_1RA0LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14458_02 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD---_1LE1RG_0LB0RF_0RC0LD_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14458_03 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LC_1LE1RF_0LB1RC_1RA---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14458_04 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_1RA---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14458_05 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LE_1LE1RB_0LB0RF_0RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14458_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LA_0RE0RF_0LF0RB_1LB---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14458_07 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1RF_0RE0LD_1LF1RA_0LG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14458_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB1LF_0LC1RE_0RF0LA_1LD0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RB1RF_0RC1LE_0LF0RA_1RD0LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14458_09 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LC1LD_0RF0LE_1LA0RA_---1LB_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RC1RD_0LF0RE_1RA0LA_---1RB_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14458_10 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_1RF1RE_0RA0LF_0LG0RD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14458_11 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_1RF1RE_0RA0LF_1LA0RD_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14458_12 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_1RF1RE_0RA0LF_1LA0RD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14458_13 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD---_1RG1RE_0RA0LF_1LA0RD_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14458_14 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RE_1RF0LE_0LD1LF_0LA---_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LE_1LF0RE_0RD1RF_0RA---_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.
