(* SBC7_18747.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18747) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18747_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1RD_0RE0LC_1LF1RA_0LA1RD_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18747_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LF0RD_1RE0LC_0RC0RE_1RG---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18747_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RA1RD_1LE0RC_1LA1LF_0LE---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_0LA1LD_1RE0LC_1RA1RF_0RE---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18747_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LD_0RE---_1RF1RC_0RB0RA_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18747_04 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LD_0RE---_1RF1RC_0RB0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18747_05 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LD_0RE---_1RF1RC_0RB0RA_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18747_06 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LD_0RE---_1RF1RC_0RB0RA_0LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18747_07 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1RD_1RE---_1LF0RA_1RB0LA_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18747_08 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1RC_1RE0LC_---1RF_1RG1RA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18747_09 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RD0LB_1RE---_1LF0RF_0RB0LG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18747_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RD0LC_1RE---_1LF0RF_0RB0LG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18747_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RD0LD_1RE---_1LF0RF_0RB0LG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18747_12 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RD0LD_1RE---_1LF0RF_0RB0LG_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18747_13 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RD0RB_1RE---_1LF0RF_0RB0LG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18747_14 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RD0RC_1RE---_1LF0RF_0RB0LG_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
