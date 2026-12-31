(* SBC7_12839.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12839) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_12839_00 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LB_0RE1RD_0RF0LB_1RB1RA_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12839_01 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0LB_1RE1RA_0RF0RE_0LC1RD_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12839_02 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB1LA_0LE0RC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB1RA_0RE0LC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12839_03 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB1LA_0LE1LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB1RA_0RE1RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12839_04 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_0LE0RB_1RC1LF_1LD1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LF0RD_0RE0LB_1LC1RF_1RD1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12839_05 : ~halts (TM_from_str "1RB---_1LC0LG_0RF0LD_1LE1RG_1RF0LD_1LG0RA_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12839_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LC1RB_0RA1RF_1RG0LE_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12839_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LC1RD_0RA1RF_1RG1RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12839_08 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_0RE0LF_0LC0RA_1RB0LA_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12839_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_0RE0LF_0LC0RA_1RB1LC_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12839_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1RE0LD_0RF1LC_0LB1RA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12839_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0RE1RB_0RF0LE_0LG0RA_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12839_12 : ~halts (TM_from_str "1RB---_1LC0RB_0LG1LD_1RE1LB_0LF0RE_0LA0LC_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RG1RD_1LE1RB_0RF0LE_0RA0RC_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_12839_13 : ~halts (TM_from_str "1RB---_1LC0RB_0RG1RD_1LE0LD_0LF1LC_1RA1LB_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12839_14 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_1LC0RF_1RF1LD_1RG0LB_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
