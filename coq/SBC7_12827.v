(* SBC7_12827.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12827) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12827_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1LC0RG_1LA1RC_1RG1RD_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12827_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1RA1LC_0RB1RG_1RG1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12827_02 : ~halts (TM_from_str "1RB---_0LC1RF_1RD1LD_0LE1LF_1LB0RA_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12827_03 : ~halts (TM_from_str "1RB---_0LC1RG_0LE0RD_1LB0LG_1RF0RD_1RA1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12827_04 : ~halts (TM_from_str "1RB---_0LC1RG_1RA1LD_0LE0RB_0RF0LE_1LB---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12827_05 : ~halts (TM_from_str "1RB---_0LC1RG_1RA1LD_0LE0RB_0RF0LG_1LB---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12827_06 : ~halts (TM_from_str "1RB---_0LC1RG_1RE1LD_0LE0RF_0RF0LG_1LB0RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LE1RD_0RE0LF_0LF0RG_1RB0LG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12827_07 : ~halts (TM_from_str "1RB---_0RC---_0LD1RD_0RE0LF_1LF0RF_0LG0RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_0RD1LD_0LE0RF_1RF0LF_0RG0LA_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12827_08 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0RB_1LD1LE_0LF0LB_0LG0LD_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_0LD0LB_1RD1RE_0RF0RB_0RG0RD_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12827_09 : ~halts (TM_from_str "1RB---_0RC0LB_0LD0LA_0LE1LG_0LA1RF_1LD0RA_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD0RA_0RE1RG_0RA1LF_1RD0LA_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12827_10 : ~halts (TM_from_str "1RB---_0RC0LB_0LD0LA_1LE0LC_1RD1LF_1LB0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD0RA_1RE0RC_1LD1RF_1RB0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12827_11 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RE_0LE---_0RG0RF_1LA---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12827_12 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE0RG_1RB0LF_1RG1RC_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12827_13 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_0LE0RG_1RC0LF_1RG0LB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12827_14 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RF_1LE0RF_1RC1RB_1RA1RG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.
