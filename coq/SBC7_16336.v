(* SBC7_16336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16336_00 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LE_1LE0RD_0LA1LC_0LC0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RE_1RE0LD_0RA1RC_0RC0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16336_01 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LE_1LE0RD_0LA1LC_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RE_1RE0LD_0RA1RC_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16336_02 : ~halts (TM_from_str "1RB1LF_0LB1LC_0RC1RD_1RE0RG_1LA0LC_0LE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16336_03 : ~halts (TM_from_str "1RB1LF_0LB1LC_0RC1RD_1RE0RG_1LA0LC_0LE0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1RC_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16336_04 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_0RE0RC_1LF1RA_0LG1RF_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16336_05 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_0RE0RC_1LF1RA_0LG1RF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16336_06 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE0RE_0LA1LC_0LG0LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD---_1RE0LE_0RA1RC_0RG0RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16336_07 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE0RE_0LA1LC_0LG0RD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD---_1RE0LE_0RA1RC_0RG0LD_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16336_08 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE0RE_0LA1LC_0LG0RE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD---_1RE0LE_0RA1RC_0RG0LE_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16336_09 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE0RE_0LA1LC_0LG1LG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD---_1RE0LE_0RA1RC_0RG1RG_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16336_10 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE1RA_0LA1RF_0LA0RG_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16336_11 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE1RA_0LE1RF_0LA0RG_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16336_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE1RA_0RA1RF_0LA0RG_0LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16336_13 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE1RA_0RA1RF_0LA0RG_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16336_14 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0LA1RG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
