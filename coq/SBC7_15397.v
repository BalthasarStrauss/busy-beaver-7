(* SBC7_15397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15397_00 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RB_0RF0RD_1RG1RA_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15397_01 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1LC1RA_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15397_02 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1LC1RA_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_03 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE1LD_1LF1RG_0LA0RA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RG1LD_0LE1RD_1RF1LG_0RA0LA_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_04 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_1LE1LF_0LA1RF_---0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0RG1LD_1RE1RF_0RA1LF_---0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15397_05 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1LD_0LE0RF_1RF1RG_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_06 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1RD_0RE0LD_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_07 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1RD_0RE0LD_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_08 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1RD_0RE0LD_1LF1RG_0LA0RB_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_09 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1RD_0RE0LD_1LF1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_10 : ~halts (TM_from_str "1RB1LC_0LC---_0RD1RD_0RE0LD_1LF1RG_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15397_11 : ~halts (TM_from_str "1RB1LC_0LC---_0RF0LD_1LE0LB_1RF0LA_1RG0RE_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0LF0RD_1RE0RB_1LF0RA_1LG0LE_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_12 : ~halts (TM_from_str "1RB1LC_0LC---_0RG1LD_1LE0LF_1RD0LA_0LE1RC_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_0LG1RD_1RE0RF_1LD0RA_0RE1LC_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15397_13 : ~halts (TM_from_str "1RB1LC_0LC---_1LD1RD_0RE1LF_1RF0LF_0LA0RG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RD1LD_0LE1RF_1LF0RF_0RA0LG_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15397_14 : ~halts (TM_from_str "1RB1LC_0LC---_1LE1RD_0RC0LF_0LA0RD_0LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RE1LD_0LC0RF_0RA0LD_0RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
