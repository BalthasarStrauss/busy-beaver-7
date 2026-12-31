(* SBC7_16681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16681_00 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1LC_1RE0LE_0RF0RD_0LA1RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0RD1RC_1LE0RE_0LF0LD_0RA1LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16681_01 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0LD_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16681_02 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0LD_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16681_03 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16681_04 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16681_05 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16681_06 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16681_07 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16681_08 : ~halts (TM_from_str "1RB1RC_0LC---_0LF1LD_0RE0LB_1LG0RC_1RD1LE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0RF1RD_0LE0RB_1RG0LC_1LD1RE_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16681_09 : ~halts (TM_from_str "1RB1RC_0LC---_0LG1RD_0RE0LA_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16681_10 : ~halts (TM_from_str "1RB1RC_0LC---_0LG1RD_0RE0RB_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16681_11 : ~halts (TM_from_str "1RB1RC_0LC---_0LG1RD_0RE0RC_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16681_12 : ~halts (TM_from_str "1RB1RC_0LC---_0RE0RD_1RC0RA_1RF0LG_0LE1RD_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_16681_13 : ~halts (TM_from_str "1RB1RC_0LC---_0RF0RD_1RE1RA_1LF0RA_1LG0LF_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16681_14 : ~halts (TM_from_str "1RB1RC_0LC---_0RG0LD_1RA0LE_1LF1LD_1RF1RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
