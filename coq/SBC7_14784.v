(* SBC7_14784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14784_00 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RG_1RE0LF_1RF1RB_1LD1LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14784_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LA0RA_0RG0LE_1LF1RB_0LD1RG_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_14784_02 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RD_1LE0RE_1LF0LA_0LG0LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LD_1RE0LE_1RF0RA_0RG0RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14784_03 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RF_0LA1LE_0LC0RF_0LF1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LF_0RA1RE_0RC0LF_0RF1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14784_04 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RF_0LA1LE_0LC1LD_0LF1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LF_0RA1RE_0RC1RD_0RF1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14784_05 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RF_0LA1LE_0LC1LD_0LF1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LF_0RA1RE_0RC1RD_0RF1RG_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14784_06 : ~halts (TM_from_str "1RB0RD_1RC---_1LA1RF_0LA1LE_0LC1RA_0LF1LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA1LF_0RA1RE_0RC1LA_0RF1RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14784_07 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LA_1RE0LE_0RG0LF_1RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14784_08 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LA_1RE0LE_0RG0LF_1RC0LF_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14784_09 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LA_1RE0LE_0RG1LF_0LE1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14784_10 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RF_1RG1LE_0RF1RA_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14784_11 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RF_1RG1LE_0RF1RA_0RG0LC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14784_12 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0RF_1RG1LE_0RF1RA_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_14784_13 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RE_0LA1LE_0LG1LF_0LA0RA_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LE_0RA1RE_0RG1RF_0RA0LA_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G D [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14784_14 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
