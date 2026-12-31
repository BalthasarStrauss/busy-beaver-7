(* SBC7_14321.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14321) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14321_00 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_0RE1RD_0RB0LC_1RC---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14321_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_0RE1RD_0RB0LC_1RC---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14321_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_0RE1RD_0RB0LE_1RC---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14321_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_0RE1RD_0RB0LG_1RC---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14321_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_0RE1RD_0RB0LG_1RC---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14321_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_0LE---_1LB0RC_0RE0RA_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1RD_0RE---_1RB0LC_0LE0LA_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14321_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_0RE1RA_0RB0LC_1RC---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14321_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_1LE---_1RB1LG_0RA1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1RD_1RE---_1LB1RG_0LA1LF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14321_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1RD_0LE0LG_0RB0RE_1RC---_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14321_09 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE1RD_0RE0RD_1LF1RC_0LA---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14321_10 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE1RD_1RC---_0LA1RB_1LE0RA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14321_11 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE1RD_1RC---_0LA1RB_1LE0RA_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14321_12 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LF1RD_1LE0LE_---0LB_0RA0LA_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RF1LD_1RE0RE_---0RB_0LA0RA_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C F [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14321_13 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RD0RB_0RE0RD_1LF1RC_0LA---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14321_14 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RD0RB_0RE0RG_1LF1RC_0LA---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
