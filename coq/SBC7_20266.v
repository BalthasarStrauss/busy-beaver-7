(* SBC7_20266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20266_00 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1RG0RB_0LF0RG_1LD0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20266_01 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RG_---0RA_0LF0RA_1LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD0LG_---0LA_0RF0LA_1RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20266_02 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD0LF_0LB1RB_0RC0RA_1LC0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20266_03 : ~halts (TM_from_str "1RB1RE_1RC1LF_0RD0LE_1LE1LG_0LB0RE_0LC1LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RF_0LD0RE_1RE1RG_0RB0LE_0RC1RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20266_04 : ~halts (TM_from_str "1RB1RE_1RC1LF_0RD1RG_1LE0LA_0LF0LG_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20266_05 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0LG_0LF0RA_1LB0RG_1RC---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0RG_0RF0LA_1RB0LG_1LC---_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20266_06 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0LA_1LE0RB_0RC0LB_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20266_07 : ~halts (TM_from_str "1RB1RE_1RC1LG_0LD---_0RA1LD_1LF0RF_0LG1RF_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20266_08 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD1LA_---1LA_1LF0RA_0LB1LC_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD1RA_---1RA_1RF0LA_0RB1RC_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20266_09 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD0LE_0LA0RB_1LF1RG_---0LB_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20266_10 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD0RC_0LA0RB_1LF---_0RA0LB_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20266_11 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD0RC_0LA0RB_1LF---_1RC0LB_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20266_12 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD0RC_0LA0RB_1LF0LE_---0LB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20266_13 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RF_1LA0LE_0LD1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20266_14 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RF_1LA0LE_0LD1LD_0RB0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
