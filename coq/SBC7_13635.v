(* SBC7_13635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=01010 d1=01110 d1a=- *)
Lemma sbc7_13635_00 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RD_1LE1RG_1LF0LE_0LA0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LD_1RE1LG_1RF0RE_0RA0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;1;0] [0] [0;1;0;1;0] [0;1;1;1;0] [0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13635_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_0LE0RA_1LF1RE_0LA1LE_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LG_0RE0LA_1RF1LE_0RA1RE_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=110011 d1a=- *)
Lemma sbc7_13635_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RA_1LF0LC_0LA0LE_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LG_1RE0LA_1RF0RC_0RA0RE_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [1;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_13635_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RA_1LF1LE_0LA1RD_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LG_1RE0LA_1RF1RE_0RA1LD_1RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;1;0] [1] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13635_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RG_1LE0RF_1LF0LD_1RG1LF_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE0LD_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE0LD_1LF1RG_0LA0RB_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_07 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE0LD_1LF1RG_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_08 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE1LF_1RC1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_09 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE1LF_1RC1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE1LF_1RC1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE1LF_1RC1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE1LF_1RC1RG_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13635_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1LD_0RE1RF_1LF1RG_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_13635_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1LE1LB_0LA1LE_1LF0RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD1LF_1RE1RB_0RA1RE_1RF0LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
