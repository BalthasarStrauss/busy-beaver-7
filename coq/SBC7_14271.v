(* SBC7_14271.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14271) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14271_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LG_1LE0RB_0LA0LG_1LG1LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD0RG_1RE0LB_0RA0RG_1RG1RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_14271_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1RE1RB_0RF0LA_1LG0RB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [1] [0] [1] [0;1;1] [0;1;0] [0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14271_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0LE0RA_1RF1RF_1LG0LD_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14271_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0RE0RA_0LF1RG_1LG1LD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14271_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RA_0LA0RC_0RG1RE_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14271_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RF_0LA0LF_1RB0LG_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101011 d1a=- *)
Lemma sbc7_14271_06 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RG_0LA0LD_1LF1LG_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14271_07 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RG_0LA0RC_1LE0LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14271_08 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE0RG_0LA0RC_1LE1RE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [0] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14271_09 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1LF_0LA0RC_0RG0LD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_14271_10 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA0RE_1LE0LG_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14271_11 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RD_1RE1RG_0RF1RB_1LG0RB_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14271_12 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RE_1RE0RA_0LA0LA_0RG0LG_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14271_13 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RF_0RE0LA_1LF1LB_0LG1RD_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LF_0LE0RA_1RF1RB_0RG1LD_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14271_14 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RG_1RE0RA_1LA0LG_0RD0LD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
