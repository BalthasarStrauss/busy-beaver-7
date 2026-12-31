(* SBC7_17295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17295_00 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LB1RC_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17295_01 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RE0LD_1RE0LA_0RF0LE_1LA1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17295_02 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RE0LD_1RE0LA_0RF1LA_1LC1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17295_03 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LD0RD_0LF0RE_1RF---_1LA1LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_1RD0LD_0RF0LE_1LF---_1RA1RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17295_04 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LE0LD_1LC1RF_1RF0RD_0RC0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_17295_05 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LE1LD_0LB1RF_1RC0RD_0RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [0] [1] [1;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17295_06 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LF1RB_1LB0RE_1LB0RG_1RA---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17295_07 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RG1LD_1LE0RC_1LF1LF_0LB0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_1LG1RD_1RE0LC_1RF1RF_0RB0LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17295_08 : ~halts (TM_from_str "1RB1RG_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17295_09 : ~halts (TM_from_str "1RB1RG_1LC0LE_---0LD_1RA1LF_0LD0RD_0LA1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_---0RD_1LA1RF_0RD0LD_0RA1RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17295_10 : ~halts (TM_from_str "1RB1RG_1LC0LE_---0RD_0LA1LE_0LF0RF_1RA1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_---0LD_0RA1RE_0RF0LF_1LA1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17295_11 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LB_1RA0LF_0RB0RD_0LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RB_1LA0RF_0LB0LD_0RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E F [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17295_12 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD1RC_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17295_13 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RF0LD_1RA0LA_1RC0RE_0LD0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17295_14 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_0RA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_0LA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
