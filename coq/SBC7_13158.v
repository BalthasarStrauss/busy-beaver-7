(* SBC7_13158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13158_00 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LA1LE_0LF0RE_1RA0LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RA1RE_0RF0LE_1LA0RG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13158_01 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LA1RG_0LF0RE_1RA0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RA1LG_0RF0LE_1LA0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13158_02 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LA1RG_0LF0RE_1RA0LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RA1LG_0RF0LE_1LA0RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13158_03 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LE1LE_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RE1RE_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13158_04 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1RA1LF_0LD0RF_0RB1RC_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13158_05 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1RA1LF_1RG0RF_0LD1RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13158_06 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1RC_0LF1RE_0LG0RC_1LA1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD1LC_0RF1LE_0RG0LC_1RA1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13158_07 : ~halts (TM_from_str "1RB---_1LC1LE_1LE0LD_1RA1LF_0LD0RE_0LG0LA_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RE0RD_1LA1RF_0RD0LE_0RG0RA_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13158_08 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_1RE1RD_0RG1RF_1LB0RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13158_09 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_1RE1LF_0LB0RA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_1LE1RF_0RB0LA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13158_10 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_1RE1LF_0LB0RF_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_1LE1RF_0RB0LF_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13158_11 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_1RE1RE_0LB1RA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_1LE1LE_0RB1LA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13158_12 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1RD_1LB0RE_0LD1RG_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA1LD_1RB0LE_0RD1LG_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13158_13 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LB_0LE---_1RA0LG_0LE0RF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RD0RB_0RE---_1LA0RG_0RE0LF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13158_14 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0RC_1RE1LG_0RF0LC_1LC0LA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RD0LC_1LE1RG_0LF0RC_1RC0RA_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
