(* SBC7_16871.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16871) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16871_00 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LE0LD_0LB1LE_0LF0RG_1RA1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0RE0RD_0RB1RE_0RF0LG_1LA1LB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16871_01 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LE0LD_0LB1RD_0LF0RG_1RA1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0RE0RD_0RB1LD_0RF0LG_1LA1LB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A D E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16871_02 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LD1LB_1RB0LF_0RF1RF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_1RD1RB_1LB0RF_0LF1LF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16871_03 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LE---_0RC0RF_1RG0LG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16871_04 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LE---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16871_05 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LE---_0RC1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16871_06 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LE---_0RC1RF_1RG0RF_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16871_07 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1LB---_0RC1RF_0LA0RG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16871_08 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1LB---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16871_09 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1RE---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16871_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1RE---_0RC1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16871_11 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LD_0RE1RF_0LC0RA_0LG---_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16871_12 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LE0RD_0LC0RB_1LF---_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_0RE0LD_0RC0LB_1RF---_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16871_13 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LD_0LE1RF_1LB---_0LG1LC_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RD_0RE1LF_1RB---_0RG1RC_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16871_14 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1RE0RA_1LB0LA_1LB0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1LE0LA_1RB0RA_1RB0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
