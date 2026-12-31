(* SBC7_16919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16919_00 : ~halts (TM_from_str "1RB1RE_0LB1RC_0LD0LG_1RD1RE_0RF---_1LG0RA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_16919_01 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD0LG_1LE1RA_0LF---_1RG0LC_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16919_02 : ~halts (TM_from_str "1RB1RE_0LC---_0LA1RD_0RE0LD_1LC1RF_0RG1RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16919_03 : ~halts (TM_from_str "1RB1RE_0LC---_0LD0LB_1RE1LF_1LA0RF_1LG0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD0RB_1LE1RF_1RA0LF_1RG0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16919_04 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RB0LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16919_05 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_1RF0RG_0LG0LC_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_16919_06 : ~halts (TM_from_str "1RB1RE_0LC---_0RD0LD_1LC0LE_1RF0LF_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16919_07 : ~halts (TM_from_str "1RB1RE_0LC---_0RD1LC_0LD1RA_1RF0LG_1RC0RF_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16919_08 : ~halts (TM_from_str "1RB1RE_0LC---_0RE0LD_1LE0RA_1LF1RG_1RA0RC_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_16919_09 : ~halts (TM_from_str "1RB1RE_0LC---_0RE0LD_1LE0RE_1LF1RG_1RA0RC_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F E [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16919_10 : ~halts (TM_from_str "1RB1RE_0LC---_0RE0LD_1LE1LE_1LF1RG_1RA0RC_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16919_11 : ~halts (TM_from_str "1RB1RE_0LC---_0RE0LD_1LE1RD_1LF1RG_1RA0RC_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_16919_12 : ~halts (TM_from_str "1RB1RE_0LC---_0RE1RD_0RC0LE_1LF1RA_0LG0RD_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_16919_13 : ~halts (TM_from_str "1RB1RE_0LC---_0RG1LD_1LE0RE_1RF1RC_1RC0LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16919_14 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RA1LF_0RG0LD_0LE0LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LA1RF_0LG0RD_0RE0RG_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
