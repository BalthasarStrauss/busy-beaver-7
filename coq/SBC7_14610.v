(* SBC7_14610.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14610) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14610_00 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_1RD0LG_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_1LD0RG_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_14610_01 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_1RG0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_1LG0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14610_02 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0LE_1LE0RA_1LB0LD_0LG1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0RE_1RE0LA_1RB0RD_0RG1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14610_03 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0RF_1LE0RA_1LB0RB_0LD1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0LF_1RE0LA_1RB0LB_0RD1LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14610_04 : ~halts (TM_from_str "1RB0RC_0LA1LG_0LD---_1RE0LE_0RF1RC_1LC1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14610_05 : ~halts (TM_from_str "1RB0RC_0LA1LG_0LD---_1RE1LG_0RF0LC_1LC1RB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_0RD---_1LE1RG_0LF0RC_1RC1LB_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_14610_06 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD---_1LE0RA_0LB0LF_1RE1RB_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD---_1RE0LA_0RB0RF_1LE1LB_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F A [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14610_07 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD---_1LE1RA_1LG0LF_1LB0RD_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD---_1RE1LA_1RG0RF_1RB0LD_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14610_08 : ~halts (TM_from_str "1RB0RC_0LA1LG_1RD0LG_1LE1RB_0RC0LF_1LC---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RG_1LD0RG_1RE1LB_0LC0RF_1RC---_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14610_09 : ~halts (TM_from_str "1RB0RC_0LA1RA_0RD0RG_1LE0LD_0LF1RF_1RD1LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14610_10 : ~halts (TM_from_str "1RB0RC_0LA1RA_1LD---_0LE0RG_1RF1LB_1RD0RD_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14610_11 : ~halts (TM_from_str "1RB0RC_0LA1RB_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14610_12 : ~halts (TM_from_str "1RB0RC_0LA1RB_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14610_13 : ~halts (TM_from_str "1RB0RC_0LA1RB_0RD---_1LE1RA_0LF1RD_0LG1LG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14610_14 : ~halts (TM_from_str "1RB0RC_0LA1RB_0RD---_1LE1RA_0LF1RD_1RE0LG_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.
