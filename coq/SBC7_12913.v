(* SBC7_12913.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12913) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12913_00 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1RA1LF_0RF0RF_0LD1RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12913_01 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_1RE0LE_1RB0LF_0RC0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12913_02 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0LD_1RE1RE_0LB0RA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0RD_1LE1LE_0RB0LA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12913_03 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_0LB1LE_0RF0RD_1LG1RE_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_0RB1RE_0LF0LD_1RG1LE_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12913_04 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LD_0LE1LF_1RA0LG_0LE0RF_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RD0RD_0RE1RF_1LA0RG_0RE0LF_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12913_05 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0LD_1RE1LF_0LB1LA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0RD_1LE1RF_0RB1RA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12913_06 : ~halts (TM_from_str "1RB---_1LC1LF_0RB1RD_1LB0RE_0LD1RG_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LB1LD_1RB0LE_0RD1LG_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12913_07 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RC1LE_0LB1RE_1LG0LG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LC1RE_0RB1LE_1RG0RG_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12913_08 : ~halts (TM_from_str "1RB---_1LC1LF_1RB1RD_1LB0RE_0LD1RG_0LG0LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LB1LD_1RB0LE_0RD1LG_0RG0RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12913_09 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12913_10 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_1LE1RG_1RF0LD_0LD0RA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12913_11 : ~halts (TM_from_str "1RB---_1LC1LG_0RF1RD_0LE1RE_1RC0LC_1LD1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12913_12 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0RD_0LE0RE_1RF1LA_0RC0LD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD0LD_0RE0LE_1LF1RA_0LC0RD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12913_13 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0RD_0LF0RE_0RC0LD_1RE1LA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RD0LD_0RF0LE_0LC0RD_1LE1RA_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12913_14 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0LD_0RB1RB_0LF0LB_1LA1RD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0RD_0LB1LB_0RF0RB_1RA1LD_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
